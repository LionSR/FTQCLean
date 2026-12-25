# T-count lower bounds: notes

Lean sources: `FTQCLean/Clifford/TCount/`. Everything stated as a theorem below is proved
there with no `sorry` and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

## Circuit model

Hadamard-free circuits: lists of `CNOT`, `X` and `T^k = diag(1, ω^k)` (`k ∈ ℤ/8`) on data
qubits `D` and clean ancillas `A`. No Hadamard, no measurement, no feedforward, no catalyst;
exact up to a global phase (`Circuit.Implements`). The `T`-count counts `T^k` with `k` odd.
`MatrixSemantics.lean` shows that `Implements` is equivalent to the statement about the product
of the gate matrices (the library's `Clifford.cnot`, the bit flip, `diag(1, ω^k)`).

## Formalized known results (Mazumder, arXiv:2610.01024v3)

| Lean name | Statement | Source |
| --- | --- | --- |
| `isotropy_floor` | self-orthogonal columns + zero cubic radical ⇒ `t ≥ 2n+1` | Cor. 16, `d = 0` |
| `Circuit.tCount_ge_of_pureCubic` | the same for circuits with clean ancillas | Cor. 16, 18 |
| `Circuit.sharing_floor` | linear CCZ patterns: `t ≥ 2n+1` | Lemma 37 |
| `Circuit.cczLayer_tCount_eq` | `m ≥ 1` disjoint CCZ: some circuit has `6m+1`, all have `≥ 6m+1` | Thm. 1 |
| `Circuit.cczFanout_tCount_ge` | fan-out of `m` CCZ: `≥ 4m+3` | Thm. 38 (lower bound) |
| `cczList_terms`, `Circuit.realize_implements` | splicing construction, `6m+1` odd terms | Lemma 39 (i) |
| `chainTerms_spec` | splicing along a path, `4k+3` odd terms | Lemma 39 (ii) |
| `Circuit.chainLayer_tCount_eq` | chain of `k` CCZ: exactly `4k+3 = 2n+1` | chain layer after Prop. 39 |
| `Circuit.tCount_ge_slice` | controlled diagonal Clifford, Gram `Γ ≠ 0`: `t ≥ 2μ + (μ mod 2)` | Campbell–Howard PRA 95 022316, App. C (lower bound; known, short new proof by splitting rows on the control bit, `SliceBound.lean`) |
| `Circuit.controlledS_tCount_ge` | controlled-`S^{⊗k}`: `t ≥ 2k + (k mod 2)` (`k = 1`: 3) | same |

The slice bound recovers the unit the isotropy floor misses on controlled unitaries with `μ`
odd (Open Problem "the missing unit on controlled unitaries"), but only for controlled
diagonal Cliffords; the general question there stays open.

## Measurement model: stabilizer nullity (known; `Nullity.lean`)

Model: postselected Clifford+`T` computations on `|0…0⟩`: library Clifford gates, gates
`T^k = diag(1, ω^k)`, and projections `ψ ↦ (1 + Q) ψ` for Hermitian Pauli `Q` (a Pauli
measurement with a fixed outcome). Adaptive computations with feedforward are covered branch
by branch. `stab ψ` is the group of Pauli operators fixing `ψ`.

| Lean name | Statement |
| --- | --- |
| `card_stab_ket0` | `|stab |0…0⟩| ≥ 2^n` |
| `card_stab_clifford` | Clifford gates do not decrease `|stab|` |
| `card_stab_tPow` | `T^k` halves `|stab|` at most |
| `card_stab_post` | postselected Pauli measurements do not decrease `|stab|` |
| `card_stab_runOps` | `|stab ψ| ≤ 2^t · |stab(final)|` (Beverland et al., arXiv:1904.01124, Thm 3.2 for these operations) |
| `mem_stab_cczState`, `card_stab_cczState` | `CCZ^{⊗m}|+⟩ ⊗ |0⟩^A` is fixed only by `Z`'s on the ancillas (nullity `3m`) |
| `cczLayer_numT_ge` | a postselected computation preparing `CCZ^{⊗m}|+⟩ ⊗ |0⟩` uses `≥ 3m` gates `T^k` |
| `mem_stab_mczState`, `mcz_numT_ge` | `C^{n-1}Z|+⟩ ⊗ |0⟩`, `n ≥ 3`: nullity `n`, so `≥ n` gates `T^k` |
| `mem_stab_tState`, `tState_numT_ge` | `|T⟩^{⊗n} ⊗ |0⟩`: nullity `n`, so `≥ n` gates `T^k` |
| `numT_ge_of_stab` | generic: trivial data stabilizers give `≥ |D|` |

So for `m` CCZ gates: `3m` (nullity, measurement + feedforward, formal here), `4m` attained with
measurement (not formalized), `6m+1` exact without Hadamards (formal), `≈ 3.63m` from stabilizer
extent (not formalized).

## New results

**Quartic lifting obstruction** (`QuarticLift.lean`). If a phase polynomial for a pure-cubic
gate with zero cubic radical has exactly `2n+1` or `2n+2` odd terms, then the linear system
over `𝔽₂`

* unknowns `αᵃᵇ ∈ 𝔽₂ⁿ`, `αᵃᵃ = e_a`, `αᵃᵇ = αᵇᵃ`,
* `F(a,b,c,g) = ∑ₑ αᵃᵇₑ T(e,c,g) + ∑_f T(a,b,f) α^{cg}_f` invariant under `b ↔ c`

has a solution (`quarticLiftable_of_tight`). Proof: at `t = 2n+1` the column space `L`
satisfies `L^⊥ = L ⊕ ⟨𝟙⟩`; at `t = 2n+2`, `L^⊥ = L ⊕ ⟨𝟙⟩ ⊕ ⟨z⟩` with `⟨z,𝟙⟩ = 1` and `𝟙`
isotropic (a rank argument with the extra column `𝟙`). Choose a totally isotropic complement
dual to the columns and orthogonal to `𝟙`, expand each product of two columns in it, and pair
two such products: the `𝟙`-components drop out, and the quartic moments
`∑ⱼ c_a c_b c_c c_g` equal `F(a,b,c,g)`, which is therefore symmetric. Consequence
(`Circuit.tCount_ge_of_not_liftable`): if the system is unsolvable, every Hadamard-free circuit
needs `≥ 2n+3` `T` gates (the floor plus two). The test is Gaussian elimination in `n·C(n,2)`
unknowns.

**Cycles do not attain the sharing floor** (`CycleObstruction.lean`): explicit certificates
(sums of 6, 9 and `≈ 2k` equations) show the system is unsolvable for

* `not_liftable_of_cycle`: a chordless cycle of `k ≥ 5` blocks (hypotheses: the leaf `p` of one
  block is adjacent to no interior cycle vertex; two specific pairs non-adjacent). These hold
  for a shortest Berge cycle of length `≥ 5` in a linear pattern;
* `not_liftable_of_square`: a cycle of 4 blocks (six non-adjacencies, all implied by being a
  shortest cycle; the diagonals `w₀w₂`, `w₁w₃` may be adjacent);
* `not_liftable_of_triangle`: three blocks `{a,b,c},{a,d,e},{b,d,f}` with `a` not adjacent to
  `f`; all other pairs may be adjacent through further blocks.

Circuit corollaries (`≥ 2n+3`): `Circuit.cycle_tCount_ge`, `Circuit.square_tCount_ge`,
`Circuit.triangle_tCount_ge`, and `Circuit.triangle_tCount_eq_fifteen`: the triangle of
Remark 41 has Hadamard-free `T`-count exactly `15` (lower bound from the obstruction, upper
bound from an explicit 15-gate circuit checked on all 64 inputs). The source obtained `15` by
exact Reed–Muller decoding; this is a decoding-free proof.

**Exact values for cycles** (`CycleExact.lean`, `ChainConstruction.lean`):
`Circuit.cycleLayer_tCount_eq`: for every `k ≥ 3`, the cycle of `k` CCZ blocks on `n = 2k`
qubits has Hadamard-free `T`-count exactly `4k + 3 = 2n + 3`. Upper bound: `chainTerms_spec`,
the splicing construction along a path (Lemma 39 (ii) of the source) written as an explicit
phase polynomial with `4k + 3` odd terms for arbitrary vertex maps, with the two ends
identified. For `k = 3` the value is the source's 15; for `k ≥ 4` it is new.

This proves the "only if" direction of Conjecture 40 (dichotomy for the sharing floor) for
every linear pattern whose cyclic component has a shortest cycle of length `≥ 4`, or contains
a triangle with an uncrossed vertex–opposite-leaf pair.

**The shortest-cycle reduction is formalized** (`ShortestCycle.lean`, `GirthObstruction.lean`).
`not_liftable_of_not_isAcyclic` and `Circuit.tCount_ge_of_not_isAcyclic` (`≥ 2n+3`) need only
two hypotheses: the incidence graph of qubits and blocks (`incGraph`) is not a forest, and the
pattern is not one whose triangles of blocks are all fully crossed (`TrianglesFullyCrossed`).
The proof takes a shortest cycle (Mathlib's girth), labels it `v₀ B₀ v₁ B₁ …`, and derives
every non-adjacency the square and cycle certificates need. A violated non-adjacency gives a
second path between two cycle vertices, and two distinct paths of total length below the girth
would close a shorter cycle (`SCycle.twostep/threestep/fourstep`). A cycle of two blocks
contradicts linearity. The only patterns not covered are those that contain triangles, all of
them fully crossed (for example Fano). The "if" direction (constructions for forests) is proved
for leaf-ordered forests in which every qubit lies in at most two blocks (below).

**Fano and `AG(2,3)` configurations** (`Steiner.lean`). Certificates with 8 and 12 equations,
found by Gaussian elimination and minimized by computer, evaluate only pairs inside blocks of
the configuration, so they hold in every linear pattern containing it:
`Circuit.tCount_ge_of_fano_or_ag33` (`≥ 2n+3`), `Circuit.fano_tCount_ge` (`≥ 17`; exact value
19 by SAT, not formal), `Circuit.ag33_tCount_ge` (`≥ 21`). The cyclic `STS(13)` (no Fano or
`AG(2,3)` subsystem) also has a 12-equation certificate (computer only). No uniform certificate
for all Steiner systems was found; restricting to equations anchored at two points works for
`AG(2,3)` and `STS(13)` but not for Fano.

**Two full pencils; Steiner systems** (`TwoPencils.lean`, new). If qubits `a ≠ b` each
pair up a set `P` (not containing them) by their blocks, with `|P| ≡ 2 (mod 4)`, the lifting
system is unsolvable: with `X y = α^{ay}_{σ_bσ_a y}`, `Y y = α^{by}_y`, the equations at
`(a,b,y,σ_a y)`, `(b,b,y,σ_b y)`, `(a,a,y,τy)` (`τ = σ_aσ_bσ_a`) say that `X+Y`, `Y` and `X`
are invariant, anti-invariant (sum 1) and invariant on the pairs of `σ_a`, `σ_b`, `τ`; summing
gives `0 = |P|/2`. Corollary `Circuit.steiner_tCount_ge`: every Steiner triple system on
`n ≡ 1 (mod 4)` qubits needs `≥ 2n+3`. Computer check: for `n ≡ 3 (mod 4)` (7, 15, 19) the
same sum is `0 = 0`; Fano-containing systems are covered by `Steiner.lean`. The theorem
only needs `P` closed under `σ_a` and `σ_b`, so any union of cycles of the cycle graph of
`(a, b)` with total length `≡ 2 (mod 4)` works. Computer search (not formal): in random
`STS(15)`, `STS(19)`, `STS(27)`, `STS(31)` such a pair `(a, b)` usually exists; in 400 random
`STS(15)`, every system without one contained a Fano subsystem. So every `STS(15)` sampled is
covered by the formal theorems. 2000 random `STS(15)` (1932 covered by two
pencils, 68 containing Fano) and 1500 random plus 32 cyclic `STS(19)` gave no uncovered
system. The first uncovered system found is the cyclic `STS(31)` with base blocks
`{0,1,3},{0,4,24},{0,5,19},{0,6,15},{0,8,21}` (Fano-free, all cycle lengths `≡ 0 (mod 4)`); its
lifting system is still unsolvable, with an 11-equation certificate whose blocks form a
15-block configuration on 16 points (`SteinerThirtyOne.lean`, `Circuit.tCount_ge_of_k31`,
for every linear pattern containing it). No Steiner system with a solvable lifting system has
been found, so no candidate for a non-forest pattern meeting the floor.

**Forests with qubit degree at most two** (`ForestConstruction.lean`, `DegreeTwo.lean`).
`Circuit.leafOrder_tCount_eq`: for blocks in a leaf order (each new block brings two new
qubits, and its third qubit is new or in exactly one earlier block) covering the qubits, the
Hadamard-free `T`-count is exactly `2n + 1` (known: arXiv:2610.01024v3, Proposition 39, covers
this case; the proof here tracks two "port" terms per free qubit, so no global collision
argument is needed). `Circuit.degreeTwo_tCount_ge`: with qubit degree at most two, no triangle
is fully crossed, so a cycle forces `≥ 2n + 3`. `exists_leafOrder` (a forest has a leaf block,
by a degree count on blocks and shared qubits) closes the loop: `Circuit.degreeTwo_floor_iff`
states that for linear covering patterns with qubit degree at most two, a Hadamard-free circuit
with `2n + 1` `T` gates exists if and only if the incidence graph is a forest. This settles
Conjecture 40 for such patterns (new).

**Splicing as a sum of flats** (computer, not formal). Lifting each block's seven-term
polynomial by a form `y_B` and correcting by `−[y_B]` represents `∑ 4·B` exactly for every
choice of the `y_B`; after merging equal parities, the `T`-count is the number of nonzero points
of odd multiplicity in the union of the 3-flats `y_B + ⟨e_i : i ∈ B⟩`. Annealing over the `y_B`
reproduces the optimum for layers, chains, fans and the triangle (15), but reaches only
`41 = 2n + 3` on the 9-block star (`n = 19`), where the lifting system is solvable and the
floor `39` is open.

**Not proved.** (i) Patterns in which every triangle is fully crossed (e.g. Steiner triple
systems with trees attached). The system is unsolvable for STS(7), STS(9), STS(13), STS(15)
by computer, but no local certificate on the 9 qubits of a fully crossed triangle exists
(checked with free "chord" variables). (ii) The "if" direction.

## Computational evidence (not formal)

* Random linear patterns (240 000, `n ≤ 11`): the lifting system is solvable iff the pattern is
  tree-like (`η_C = m_C − 1` for all components). No mismatch.
* The 9-block pattern of the source (one qubit in three blocks, every other qubit of those blocks
  in one further block), where the splicing routing fails: the system is solvable, so the
  obstruction says nothing; the "if" direction stays open there.
* Random non-degenerate pure-cubic forms, exact floor attainment by SAT: `n = 5`: 4732/4732
  agree (all attain); `n = 6`: 368/368 agree (128 attain, 240 do not). So at `n ≤ 6` the
  obstruction appears to decide floor attainment exactly (sampled, not exhaustive).
* `n = 7` linear patterns (all, by SAT): every pattern with a cycle (including the Fano plane)
  misses the floor `2n+1`.
* Fano plane (row-based SAT): Hadamard-free `T`-count `19 = 2n+5`; the lifting obstruction gives
  only `≥ 17`.
* **A lifting hierarchy (paper argument, not formalized).** For `t = 2n+1+s`, write
  `L^⊥ = L ⊕ W` with `𝟙 ∈ W`, `dim W = s+1`, `W` nondegenerate. With `D` dual to `L`, isotropic
  and orthogonal to `W`, `c_a c_b = M α^{ab} + ω_{ab} + ∑ T(a,b,h) d_h` with `ω_{ab} ∈ W ∩ 𝟙^⊥`,
  and the quartic moments are `F(a,b,c,g) + B(ω_{ab}, ω_{cg})`. Removing the radical part of
  `𝟙`, `ω` lives in a nondegenerate space of dimension `2⌊s/2⌋` (`B` the identity or a sum of
  hyperbolic planes), and `ω_{aa} = 0`. Level 0 (`s ∈ {0,1}`) is the formal linear system;
  level 2 (`s ∈ {2,3}`) is a quadratic system. By SAT: level 2 is unsolvable for the Fano plane
  (so `δ ≥ 19`, matching the exact value) and solvable for the triangle; on random `n = 7`
  cubics the predicted bound `2n+1 / 2n+3 / 2n+5` agrees with the exact value whenever the
  exact search finished.
* Row-based SAT (unknowns: the `t × n` parity matrix, XOR moment constraints) is far faster than
  the `2^n`-variable coset formulation; the source's 9-block pattern (`n = 19`, `t = 39`) did not
  finish in 13 CPU-minutes.

## Dead ends (one line each)

* Plain SAT/CP-SAT coset decoding stalls already at `n = 8`, `w = 17` (4-cycle).
* Counting rows per block projection: every block needs its 7 nonzero projections, but the
  counts do not add up to a contradiction for cycles.
* Closure search for fully crossed triangles (add the forced cross blocks until a robust
  certificate appears): diverges, new vertices keep being forced.
* Restricting to the variety `{x : x_b x_c = ℓ_bc(x)}` for non-adjacent pairs: its size (up to
  19 points for the triangle) does not by itself exclude 13 points.
* Internal Hadamards (Open Problem "internal Hadamards"): compute–uncompute of ANDs costs `8m`;
  the AND state needs `≥ 4` by stabilizer extent, so single-ancilla AND strategies cannot beat
  `7` for one CCZ. No counterexample to the floor found; no proof.
* Item 4, superlinear exact stabilizer rank: not attempted beyond a literature check. The
  best exact lower bound known is `Ω(n)` (Peleg–Shpilka–Volk), and a superlinear bound is a
  recognized open problem. No elementary idea was found, so no budget was spent on it.

## The 9-block star (open)

The star (qubit 0 in three blocks, each other qubit of those blocks in one outer block;
`n = 19`) is the smallest forest outside arXiv:2610.01024v3, Proposition 39 (some block has four
neighbours in every splice forest). Floor `39`; best known `41`. What was tried (computer only):

* Tight-case SAT. At `t = 2n+1` every representation extends to rows `(y_j, z_j)` with
  `y_a y_b = ∑ₑ αᵃᵇₑ y_e + ∑_f T(a,b,f) z_f` per row and `[Y Z]ᵀ[Y Z]` hyperbolic. This encoding
  (with gauge fixing `α^{p(f)}_e = 0, e ≥ f`, and a `ℤ/3`-symmetric variant) decides the chain,
  fan, triangle and 4-cycle instantly but times out on the star. It also times out on the chain of
  9 blocks (`n = 19`), where 39 is known to exist, so a timeout carries no information.
* Splicing (sums of lifted seven-term blocks): minimum 41 by annealing.
* Not all optimal representations are splicing: the 3-block fan has 288 representations with 15
  rows, of which 72 are flat sums (closed under the cubic-preserving transvections). Its
  non-splicing ones are pairs of Lempel factorizations (controlled-Clifford type).
* Fan representation plus ports: attaching the 6 outer blocks to 6 disjoint ports
  `{m, m + e_u}` of a 15-row fan representation would give 39; none of the 288 has 6 disjoint
  ports. But a "peeling" reduction (every optimal representation is such a port extension) is
  false already for chains of 2 and 3 blocks, even up to transvections, so this does not prove
  `≥ 41`.
