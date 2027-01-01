# Referee report: "the condition z > D is necessary in the worst-case model"

Date: 2026-12-25. Reviewed: `docs/research/coherent-noise/correlated_noise_exponent.md`, commit 2e9b9537 on `claude/tcount-lower-bounds-lean`. I concentrated on §3.1, plus the novelty of the observation.

The sources are AKP, arXiv:quant-ph/0510231v1, and Preskill, arXiv:1207.6131v2. Both were read from the arXiv PDFs with pdftotext.

**Verdict.** The lemma and the proposition of §3.1 are correct. But in AKP's class as they define it, the proposition is close to immediate, and **it needs neither ancillas nor two-body system couplings**. The note should present the ancilla construction as a strengthening: genuine two-qubit couplings among system qubits only, with no bath. That version is correct under explicit hypotheses on the scheme. The novelty claim should be weakened accordingly. I found no paper that states the no-go, but in AKP's own model it follows from the definitions in a few lines.

## 1. Is the Hamiltonian admissible in AKP's model?

AKP, eqs. (1) and (4), verbatim:
- "H_S is the time-dependent Hamiltonian of the system that realizes the ideal quantum circuit, H_B is an arbitrary Hamiltonian of the bath, and H_SB couples the system to the bath."
- "H_SB = Σ_<ij> H_ij, where the sum is over all pairs of system qubits; H_ij acts collectively on the pair of qubits <ij> and on the bath. (By convention, H_ij = H_ji = H_<ij>.) Since any pair of system qubits can interact, we call this the long-range noise model."
- Eq. (5): "provided that for each qubit i and at each time Σ_j ‖H_ij‖ t_0 < η_0."
- Eq. (6): "if the interaction between system qubits decays algebraically so that ‖H_ij‖ < δ/|i−j|^z … then the sum in eq. (5) converges in the limit of an infinite D-dimensional system provided that z > D."
- Later: "no restriction need be imposed on the bath Hamiltonian H_B". Nothing restricts the initial state of the bath. The proof bounds operator norms of sums of fault paths, so it holds for every bath state.

Answers to the coordinator's questions:
* **Couplings among system qubits only?** Yes, they are allowed. `H_ij` is any operator on the pair `<ij>` and the bath, so a bath-free `J X_i ⊗ P_j` qualifies.
* **Are ancillas system qubits?** In AKP, yes. AKP say nothing about ancillas. "All pairs of system qubits" includes every qubit the circuit uses, and nothing isolates fresh qubits. So the note's `H_ij = J_ij X_i ⊗ P_j` is admissible, with `‖H_ij‖ = |J_ij|`.
* **Is the proposition then immediate?** Yes, and this is the main point of the report. Nothing in AKP's text requires `H_ij` to act nontrivially on `j` or on the bath. Two choices are admissible:
  - `H_ij = J_ij X_i ⊗ I_j`. Then `Σ_j H_ij = h_i X_i` with `‖h_i X_i‖ t_0 = Σ_j ‖H_ij‖ t_0`, the left side of eq. (5).
  - `H_ij = J_ij X_i ⊗ Z_{b_ij}`, with one bath qubit `b_ij` per pair in `|0⟩` and `H_B = 0`. This acts nontrivially on the bath.

  Either gives the field `Π_i e^{−iτ h_i X_i}` on the system exactly, with no fresh ancillas and no assumption on the scheme beyond the idle logical support `S`. For `z ≤ D` the field is unbounded on large systems.

  So "z > D cannot be dropped from (6)" just says that eq. (5) bounds the total coherent field on a qubit, and that a power-law bound with `z ≤ D` does not bound it. In AKP's class this is close to definitional. If the system qubits of `S` are not idle, a field of angle order 1 on every qubit still destroys any code; the exact logical operator is not needed.
* **Preskill 1207.6131 has two differences** that matter for the ancilla version.
  - His `k`-body terms "H^(k)" act on `k` system qubits and the bath. The strength is `η̃_1^(k)`, eq. (4), "the maximum is over all system qubits and all times". The `X_i ⊗ I_j` example is again admissible as a 2-body term.
  - His model isolates ancillas, quoted verbatim: "we suppose that ancilla qubits are perfectly isolated from the bath until 'opened' at the onset of the gadget in which they participate … these qubits are 'closed' (their coupling to the bath is turned off) at the conclusion of the gadget". So in Preskill's model, fresh ancillas can couple only inside their gadget (see §3).

## 2. The computation

Correct.
- The terms `X_i ⊗ P_j` (`i ∈ S`, `j ∈ A`, `S ∩ A = ∅`) commute pairwise. `X_i` and `X_{i'}` commute, and `P_j` and `P_{j'}` commute because they are on different qubits or are the same operator.
- So `e^{−iτH} = Π_{ij} e^{−iτ J_ij X_i ⊗ P_j}`. On `|a_j⟩` we have `P_j = +1`, which gives `Π_i e^{−iτ h_i X_i}` with `h_i = Σ_j J_ij`, and `e^{−iπX/2} = −iX`.
- Rescaling `0 ≤ J_ij ≤ δ|i−j|^{−z}` to get exactly `t_0 h_i = π/2` is possible as soon as `Σ_j δ|i−j|^{−z} t_0 ≥ π/2`.
- The lattice estimate `Σ_{r ≤ R} r^{D−1−z}` (order `R^{D−z}` for `z < D`, order `log R` for `z = D`) and the threshold size `exp(O(1/(ρδt_0)))` at `z = D` are right.

**A defect: the robustness claim for mixed ancillas.** The note says "for mixed ancillas of fidelity `1 − ε`, the same Hamiltonian errs by `O(√ε)` per qubit of `S` (a standard perturbation bound)". The justification is too loose, because qubit `i` couples to unboundedly many ancillas.
- For diagonal (classical) errors `s_j = ±1` with `P(s_j = −1) ≤ ε`, the angle on `i` is `τ Σ_j J_ij s_j`. Its mean is within `2ε·π/2` of `π/2`, and its variance is at most `4ε τ² Σ_j J_ij²`. That is small for `z > D/2`, and of order `R^{D−2z}` otherwise. Off-diagonal errors need a separate argument.
- The conclusion still holds: the angle stays near `π/2` with high probability, and a logical error results with high probability. But the note should either write this argument or drop the "standard" claim.

## 3. Does the attack apply in a real scheme? When are ancillas in known states?

The ancilla version needs, at one time step:
- (a) the logical support `S` idle;
- (b) a set `A` of qubits whose states are known, unentangled pure states for the whole step, coupled to the system and dense enough that `Σ_{j∈A} |i−j|^{−z}` diverges.

The noise is chosen by the adversary, which may leave every preparation ideal. A qubit `j` is in a known pure state from the end of its preparation until its first entangling gate. The adversary may also use time-dependent `P_j(t)` to follow known single-qubit gates.

* **In AKP's model** nothing isolates fresh qubits. In synchronous schemes, such as surface-code or Steane-type rounds, the ancillas of a round are prepared at the same step, at a fixed positive density, and data qubits often idle during that step. So (a) and (b) hold for standard schemes. But a scheme could avoid them, for instance by never letting data idle while ancillas wait, or by entangling every ancilla in the step after its preparation. **The proposition is a statement about schemes satisfying (a) and (b), not about all schemes.** The note does say this in "What this does not say". The headline "AKP's condition `z > D` is sharp" should say "sharp for the worst-case class", which is in fact immediate from §1, and "for schemes with (a)–(b)" in the ancilla version.
* **In Preskill's model** an ancilla is coupled only between the onset and the end of its own gadget. The window is then the preparation location inside the gadget. That is one time step if the gadget starts with preparations, and zero if the gadget's first gate on that ancilla is entangling. Whether a dense set of opened, unentangled ancillas coexists with idle logical support depends on the gadget schedule. It is not automatic.
* **Without fresh ancillas**, the bath version of §1 does the job in AKP's model, but not in a model where the bath is adversarial yet starts in an unknown or thermal state. That is the setting of §3.2 and of Ng–Preskill. There the construction must create the known states itself, which is what §3.2 does with the commutator part. I did not referee §3.2.

## 4. Novelty

- **AKP** state only the sufficient direction ("provided that z > D") and say nothing about `z ≤ D`, as the note says. Their closing line is "sufficiently weak long-range interactions among the qubits … are compatible in principle with fault-tolerant quantum computation".
- **Preskill 1207.6131**, verbatim: "the condition for scalability derived in Theorem 1 is merely sufficient and not necessary". He also says "Skeptics are invited to explain why no quantum engineer could ever build a system with noise meeting this criterion". Neither paper states a counterexample for slow decay.
- **Ng–Preskill (0810.4953)** and **Novais–Mucciolo–Baranger (quant-ph/0607155)**: the note's quotes are consistent with what I know of these papers. I did not re-read them. Novais–Mucciolo–Baranger state the "lower critical dimension" question as open.
- **Terhal–Burkard**: AKP cite them as [7], for a model with a local bath per qubit, "Phys. Rev. A 71, 012336 (2005)". Slow spatial decay of couplings is outside that model.
- **Later work:** a web search found no rigorous no-go stated for Hamiltonian noise with `z ≤ D`. [AKP, HTML](https://arxiv.org/html/quant-ph/0510231) and [the Caltech copy](https://www.preskill.caltech.edu/pubs/preskill-2006-long-range.pdf) contain no such statement. An educational page ([scipedia](https://scipedia.bohrium.com/en/sciencepedia/feynman/quantum_information_quantum_computation-the_threshold_theorem_for_fault_tolerance)) asserts a `1/r²` no-go without a source. It is not citable.

**Assessment.** As far as I can tell, the observation is not in print as a statement. But in AKP's class it is a few lines from the definitions (§1). It is publishable only as a remark: "eq. (5) is sharp: a uniform coherent field saturates it". The ancilla construction adds that the remark survives without a bath and with genuine two-qubit couplings, under hypotheses (a)–(b). The interesting open problems are the note's §4.1–4.2: fixed, non-adaptive couplings, and zero mean field with `D/2 < α ≤ D`. The note itself flags these. They should be the headline, not §3.1.

## 5. Requested changes

1. Add the one-line example `H_ij = J_ij X_i ⊗ I_j`, or the bath-qubit version, to §3.1. State that in AKP's class the sharpness of `z > D` is immediate from eq. (5), and present the ancilla lemma as the bath-free, genuinely two-body strengthening.
2. State hypotheses (a)–(b) in the proposition itself, and note Preskill's opened/closed ancilla convention, which limits the window to preparation locations inside a gadget.
3. Replace the "`O(√ε)`, standard perturbation bound" sentence with the mean-and-variance argument of §2, or remove it.
4. Weaken "a new angle" to "a remark". Point to §4 as the real open problems.
