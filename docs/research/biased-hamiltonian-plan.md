# Hamiltonian biased noise: plan

Target: the remark in Aliferis–Preskill, arXiv:0710.1301 (closing paragraphs of the main text,
p. 4): "We have analyzed the performance of our scheme for local stochastic biased noise; using
techniques described in [8, 14, 15], a more realistic Hamiltonian biased noise model could also be
analyzed." Here [8] is AGP quant-ph/0504218, [14] is Terhal–Burkard quant-ph/0402104 and [15] is
AKP quant-ph/0510231. A search of arXiv found no rigorous threshold for coherent or system–bath
noise that is diagonal in `Z` up to a small off-diagonal part. That is an absence in a limited
search, not a proof of absence.

## Sources read

These texts were read in full: 1904.09474v4, 1905.00450v1, 0710.1301v3, 0806.0383v2,
1211.1400v2 and 1509.05032v2.

- **Aliferis–Preskill (0710.1301).**
  - The fundamental gates are `CPHASE`, `P|+⟩`, `M_X` (and `P|+i⟩`, `P|T⟩`), eq. (1). They do
    **not** assume a bias-preserving `CNOT`. Their logical `CNOT` is a measurement-based gadget
    built from `CPHASE` gates (Fig. 4, Appendix A).
  - The noise model is local stochastic biased noise: rate `ε` for preparations, measurements and
    dephasing faults in `CPHASE` (Kraus operators diagonal), and rate `ε′` for all other faults in
    `CPHASE`.
  - Storage faults are excluded by staggering.
- **Guillaud–Mirrahimi (1904.09474), Appendix A.**
  - Definition 1: `U ∈ U(4)` is bias preserving if `[U Z_j U†, Z_k] = 0`, `j, k ∈ {1, 2}`. This is
    equivalent to `U Z_j U† ∈ span{Z₁, Z₂, Z₁Z₂}`.
  - Lemma 1: the set `B` of such unitaries is a closed subgroup (the text says "U(2)", a typo for
    U(4)).
  - Theorem 1: "The unitary operator CNOT is not a member of C", where `C` is the identity
    component of `B`. That is, no continuous path in `B` joins `I` to `CNOT`. The proof uses Lie
    algebra arguments: the Lie algebra of `C` is spanned by `I, Z₁, Z₂, Z₁Z₂`, so `C` is the group
    of diagonal unitaries.
  - The Toffoli gate, `n` qubits and qudits are asserted but not proved.
- **Puri et al. (1905.00450).** The CX no-go appears only as an example with one Hamiltonian
  (eq. (2)), and Sec. VI calls it a "no-go conjecture". Appendix VII.F is a different argument
  about end-point gates: no exact Hadamard gate is a product of bias-preserving gates.

## Part (i): the no-go, with a new proof that also gives the unproved extensions

**Statement to formalize.** Let `n ≥ 1` and let `U : [0, 1] → U(2ⁿ)` be continuous with
`U(0) = 1`. Suppose that for every `t` and every `j`, the operator `U(t) Z_j U(t)†` is diagonal.
Then `U(t)` is diagonal for every `t`. In particular `U(1)` is not `CNOT`, `Toffoli`, `SWAP`, or
any gate that is not diagonal.

The hypothesis "diagonal" is weaker than GM's span condition: the span of `I` and the `Z`-strings
is exactly the set of diagonal matrices. So this covers GM's Theorem 1 and extends it to `n`
qubits and to every non-diagonal gate, Toffoli included.

**Proof.** It is elementary, with no Lie theory.

1. If `V Z_j V†` is diagonal for all `j`, then conjugation by `V` maps every diagonal matrix to a
   diagonal one, because the `Z_j` generate the diagonal algebra. Applied to the projector
   `|k⟩⟨k|`, this shows that `V|k⟩` is a unit vector times a basis vector. So `V` is monomial: a
   permutation matrix times a diagonal unitary.
2. For a monomial unitary every entry has modulus 0 or 1. Along the path, `t ↦ |U(t)_{ab}|` is
   continuous with values in `{0, 1}`, so by the intermediate value theorem it is constant. It
   equals `|δ_{ab}|` at `t = 0`.

**Physical reading.** As in GM, the path is the time-ordered evolution of a gate, and the
condition at time `t` says that a `Z` error inserted at `t` is still `Z`-type at the end of the
gate. The condition belongs on the propagator from `t` to the end, which is `U(1) U(t)⁻¹`; the
set of bias-preserving unitaries is a group, so the two forms are equivalent.

**Lean cost.** About 1–2 days, roughly 300 lines. The pieces are: the diagonal algebra generated
by the `Z_j` (on `Fin n → Bool` indices); monomiality from the projectors; continuity of entries
via `Matrix` norms; and the intermediate value theorem on `unitInterval`.

## Part (ii): a threshold for Hamiltonian biased noise

### What exists in the library

- `FT/Assumptions/PhaseCodeThreshold.lean` proves the threshold surface for **stochastic** biased
  noise at the gadget level, with the variant `bp = false` that has no bias-preserving `CNOT` and
  uses the measurement-based `CNOT`.
- `FT/Tower/PhaseCode*.lean` gives whole-circuit thresholds for stochastic biased noise. These use
  a transversal `CNOT` and do not model bias preservation of the `CNOT`.
- `FT/Tower/Coherent.lean` and `CoherentClifford*.lean` give thresholds for coherent
  non-Markovian noise with a shared bath. These are unbiased: the faulty part of each location has
  norm at most `q`.

### The new angle

**(a) Which locations can be biased at all.** Part (i) shows that a `CNOT` cannot be. Three kinds
of location are automatically fine:

- Preparation of `|+⟩` and measurement of `X`: any fault there acts on `|+⟩` as `a I + b Z`, and
  likewise before the measurement. So these locations are automatically "phase-type", with no
  assumption on the noise. This is a small lemma.
- Idle locations and `CZ` (or `CZ(θ)`): the ideal Hamiltonian is diagonal. If the bath coupling
  is `H_D + H_O`, with `H_D` diagonal on the computer (any bath operator) and `H_O` off-diagonal,
  then the evolution generated by `H_ideal + H_D + H_bath` is block diagonal in the computational
  basis. So its faulty part lies in `span{Z-strings} ⊗ B(bath)`.
- By the Duhamel bound, the full evolution differs from the block-diagonal one by at most
  `∫ ‖H_O‖`.

This is the Hamiltonian-to-location lemma. It gives the coherent biased location model:

`V_l = G_l + D_l + O_l`, where `D_l ∈ span{Z-strings on supp l} ⊗ B(bath)`, `‖D_l‖ ≤ q_Z` and
`‖O_l‖ ≤ q_X`.

**(b) Two-type fault-path expansion.** This is the analogue of Claim 15.8 with two kinds of
fault. A location set is bad if it has two phase faults or one other fault in an extended
rectangle (`t = 1`), as in `PhaseTower.critB`. The bound is

`‖∑_{Φ ⊇ S} W_Φ‖ ≤ (c₁ q_Z² + c₂ q_X)^{|S|}`,

with constants from the extended-rectangle size (51 for the existing phase code). This
generalizes `DagExRec.Wiring.norm_sum_superset_bad_le_truncRate`.

**(c) Lemma 14.5 in Hilbert space.** Expand each fault path into Pauli faults, as in
`QCoh.mem_span_skraus`. Diagonal faults expand into `Z`-strings only, so each Pauli-fault circuit
falls under the stochastic biased reduction (`PhaseTower.phaseReduction`). Glue this to the
coherent tower with the `cbadS` machinery of `CoherentCliffordTower`.

### Lean cost

The two parts of the step-(a) lemma are easy. The rest is not:

| step | lines | time |
|---|---|---|
| (a) Duhamel and block-diagonal lemma, finite dimensions, piecewise-constant Hamiltonians | about 500 | 2–3 days |
| (b) two-type amplitude count | about 1k | about 1 week |
| (c) the full tower | several k | 2–4 weeks |

Step (c) needs a phase code whose gadgets use only `CZ`, `|+⟩` and `M_X` (the whole-circuit
`PhaseTower.pft` uses `CNOT`s, in the cat preparation, the EC and the `Z` measurement). It also
needs a coherent tower over two code layers.

A medium deliverable that stops at the gadget level, (a) + (b) + the one-level statement, takes
about 2 weeks. It would be the coherent analogue of `sum_isBad_le` in `PhaseCodeThreshold.lean`.

## Status of (i) and (a)

Both are done:

- `FTQCLean/FT/Assumptions/BiasPreservingNoGo.lean`
- `FTQCLean/FT/Assumptions/BiasedHamiltonian.lean`, with the Duhamel bound instantiated on
  matrices with the `L²` operator norm (`norm_matrix_exp_sub_exp_le`).

## Part (b): the two-type amplitude count, paper proof

The target is the coherent analogue, for one extended rectangle, of
`PhaseCodeThreshold.sum_isBad_le`. That lemma states:

> `P(bad) ≤ C(A, t+1) p_Z^{t+1} + A p_X`

### Setting

**Locations.** `L` is a finite set of locations, those of one extended rectangle, with `|L| = A`.
Each location `l` acts by an operator `V_l = G_l + D_l + O_l` in a normed algebra, for example
operators on computer ⊗ bath, with:

- `‖G_l + D_l + O_l‖ ≤ 1`, `‖D_l‖ ≤ q_Z`, `‖O_l‖ ≤ q_X`;
- `G_l` the ideal part, `D_l` the dephasing part, `O_l` the rest.

By (a), every location of the Aliferis–Preskill gate set has this form: `CZ`, idle and
`Z`-rotations with `q_Z = T ‖H_D‖` and `q_X = T ‖H_O‖`. At `|+⟩` and `M_X` locations every fault
is of dephasing type.

**Typed fault paths.** These are `Φ ⊆ L ⊕ L`, as in `PhaseCodeThreshold`: `inl l` marks a
dephasing fault at `l`, and `inr l` any other fault. The operator `W_Φ` is the time-ordered
product of the factors

| `inl l ∈ Φ` | `inr l ∈ Φ` | factor |
|---|---|---|
| no | no | `G_l` |
| yes | no | `D_l` |
| no | yes | `O_l` |
| yes | yes | `0` |

So `∑_Φ W_Φ = ∏ V_l`, time-ordered.

### B1. Two-type local boundedness

**Claim.** `W` is `IsLocallyBounded` with the rates `biasedRate q_Z q_X`:

`‖∑_{Φ ⊇ S} W_Φ‖ ≤ q_Z^{|S ∩ inl|} q_X^{|S ∩ inr|}`.

**Proof.** `∑_{Φ ⊇ S} W_Φ` is the time-ordered product with the following factor at each `l`:

- `0` if both `inl l` and `inr l` are in `S`;
- `D_l` if only `inl l` is in `S`;
- `O_l` if only `inr l` is in `S`;
- `V_l` otherwise.

The norm is submultiplicative and `‖V_l‖ ≤ 1`, which gives the bound. This is the two-type form
of `QCoh.QNoise.sum_pathOp_and_isLocallyBounded` (eq. (15.61)). In Lean it is proved for lists of
elements of a normed ring, by induction on the list.

### B2. Amplitude representation with non-uniform rates

This generalizes `NonMarkovianLevelReduction.hasRep_indicator` together with `norm_sum_smul_le`.

**Statement.** Let `W` be locally bounded with nonnegative rates `p : X → ℝ`. Let `E` be a set of
fault paths that depends only on the faults inside `C`, and let `U ⊇ E` be upward closed. Then

`‖∑_{Φ ∈ E} W_Φ‖ ≤ ∑_{Υ ⊆ C, U Υ} ∏_{x ∈ Υ} 2 p(x)`.

**Proof.** The same Möbius argument as eqs. (15.79)–(15.84):

1. Write `1_E(Φ) = ∑_{Υ ⊆ Φ ∩ C} a_Υ` with `a_Υ = ∑_{Ξ ⊆ Υ} (-1)^{|Υ| - |Ξ|} 1_E(Ξ)`, using
   `sum_powerset_moebius`.
2. Then `∑_{Φ∈E} W_Φ = ∑_{Υ ⊆ C} a_Υ ∑_{Φ ⊇ Υ} W_Φ`.
3. `|a_Υ| ≤ 2^{|Υ|}`, and `a_Υ = 0` unless `U Υ`.
4. Bound `‖∑_{Φ ⊇ Υ} W_Φ‖` by `∏_{Υ} p`.

The only change from the library is the cost term, `∏_{x∈Υ} p(x)` in place of `q^{|Υ|}`.

### B3. The one-level bound

**Setting.** Let the extended rectangle tolerate `t` dephasing faults: `Good ρ` holds whenever
`count ρ ≤ t`. This is the hypothesis `hG` of `sum_isBad_le`, proved for every gadget of
`PhaseCodeThreshold` (`memGood_of`, …, `measCnotGood_of`, with `bp = false` for the gate set
without `CNOT`). Let `bad = IsBad Good`, the library's definition: a non-dephasing fault, or a
realization of the dephasing faults that is not `Good`.

**Theorem.**

`‖∑_{Φ bad} W_Φ‖ ≤ (C(A, t+1) (2 q_Z)^{t+1} + 2 A q_X) (1 + 2 q_Z)^A (1 + 2 q_X)^A`.

**Proof.**

1. Apply B2 with `C = L ⊕ L` (the event is trivially local) and `U Υ` = "`Υ` contains a set of
   `malFamily t`". `U` is upward closed, and `U ⊇ bad` by `exists_malFamily_subset hG`.
2. Bound the cost by a union over the malignant sets `M`:
   `∑_{Υ ⊇ M} ∏_Υ 2p = ∏_M 2p · ∏_{x ∉ M} (1 + 2 p(x)) ≤ ∏_M 2p · ∏_{L ⊕ L} (1 + 2p)`.
3. Then `∑_{M ∈ malFamily} ∏_M 2p ≤ C(A, t+1)(2q_Z)^{t+1} + A (2 q_X)`. This is
   `sum_malFamily_le` at the rates `2 q_Z`, `2 q_X`.

**Corollary.** With `A = exRecSize false t`, every extended rectangle of the Aliferis–Preskill
protocol (`CZ`, `|+⟩`, `M_X`, measurement-based `CNOT`) under Hamiltonian biased noise has a bad
part of norm at most

`c(t) (q_Z^{t+1} + q_X)`, for `q_Z, q_X ≤ 1/(2A)`, with `c(t) = (2^{t+1} C(A,t+1) + 2A) e²`.

### What (b) does not give

- **Overlapping extended rectangles.** The bound `‖∑_{Φ ⊇ S} W_Φ‖ ≤ (c₁ q_Z^{t+1} + c₂ q_X)^{|S|}`
  for sets `S` of bad extended rectangles that overlap needs the truncation of Procedure 14.1,
  as in `norm_sum_superset_bad_le_truncRate`, with types. It belongs to (c).
- **The meaning of the good part in Hilbert space.** A path with at most `t` dephasing faults and
  no other fault expands into `Z`-string faults at at most `t` locations. The gadget lemmas then
  give the right decoded outcome. This needs a Hilbert-space semantics of the phase-code gadgets,
  which `PhaseCodeThreshold` does not have (its semantics is combinatorial, by phase patterns).
  It belongs to (c).

### Lean plan for (b)

| piece | lines |
|---|---|
| B1, the time-ordered product over a list in a normed ring | about 120 |
| B2, the weighted Möbius bound | about 100 |
| B3, with `malFamily` and `exists_malFamily_subset` from `PhaseCodeThreshold` | about 120 |
| the corollary with `exRecSize` | about 40 |

Total about 380 lines, under the 500-line checkpoint.
