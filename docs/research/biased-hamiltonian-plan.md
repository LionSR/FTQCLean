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
