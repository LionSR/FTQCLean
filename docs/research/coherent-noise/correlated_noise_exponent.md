# Fault tolerance under power-law correlated noise: the exponent α ≤ D

Status: paper. The proposition of §3.1 was formalized (commit efa12a70, 404 lines) and then not kept,
because `LocalDecoder.Sweep.Circuit.power_law_no_memory` (FT/LocalDecoder/SweepingMachine/Environment/LongRangeFailure.lean) already
proves the same mean-field construction for the toric code in `D = 2`, with a stronger conclusion
(no recovery works).
A referee check (a separate reviewing agent) found the errors corrected below; its labels E1–E4, G1–G2 are cited. Quotes were read through a fetch tool, from the arXiv HTML of
the versions named, not from the journal versions; a referee should check them. Quotes cut for
length are joined with "…".

## 1. What is proved, and what is stated as open

**Aharonov–Kitaev–Preskill (AKP)**, arXiv:quant-ph/0510231v1, PRL 96, 050504 (2006). A letter
without section numbers.

* Model, eq. (1) and (4): `H = H_S + H_B + H_SB`, `H_SB = Σ_<ij> H_ij`, "where the sum is over all
  pairs of system qubits; H_ij acts collectively on the pair of qubits <ij> and on the bath".
  "no restriction need be imposed on the bath Hamiltonian H_B". The norm is the sup operator
  norm, and H may depend on time.
* Hypothesis, eq. (5): an arbitrarily long computation "can be accurately and efficiently
  simulated provided that for each qubit i and at each time" `Σ_j ‖H_ij‖ t_0 < η_0`.
* Power law, eq. (6): `‖H_ij‖ < δ/|i−j|^z`; "the sum in eq. (5) converges in the limit of an
  infinite D-dimensional system provided that z>D".
* Nothing is said about `z ≤ D`. The closing paragraph: "sufficiently weak long-range
  interactions among the qubits … are compatible in principle with fault-tolerant quantum
  computation."

**Preskill**, arXiv:1207.6131v2, QIC 13, 181 (2013).

* k-body terms `H^(k)` acting on k qubits and the bath, eq. (2), with the strength
  `η̃_1^(k) = max_{i1} Σ_{i2..ik} ‖H^(k)_{i1..ik}‖ t0` (eq. 4), "the maximum is over all system
  qubits and all times". Theorem 1 and its corollaries: scalable if `α < α0 ≈ 10^-5`.
* "we take for granted that 'pretty good' fresh ancillas can be prepared at any time."
* "the condition for scalability derived in Theorem 1 is merely sufficient and not necessary."
* "Skeptics are invited to explain why no quantum engineer could ever build a system with noise
  meeting this criterion."

**Ng–Preskill**, arXiv:0810.4953v1, PRA 79, 032318 (2009). Gaussian bath, two-point function
`Δ`, noise strength eq. (27): `ε² = C max_Loc ∫_{1,Loc} ∫_{2,All} |Δ̄(1,2)|`. For critical baths
(eq. 34–36) the criterion is `D + z < 2δ`. "If it is not satisfied, then scalable quantum
computing might still be possible, but our version of the threshold theorem does not guarantee
it."

**Novais–Mucciolo–Baranger**, arXiv:quant-ph/0607155v2, PRL 98, 040501 (2007). The flow
`dλ*/dℓ = (D + z − 2δ) λ*` (eq. 14). "The critical condition is when D+z=2δ. In this particular
case, correlations between hypercubes introduce logarithmic corrections". The open question:
"An important question that remains open is if there is also a "lower critical dimension",
namely a criterion for the impossibility of proving resilience." The long version is
arXiv:0710.1624 (PRA 78, 012314); I have only its abstract: "if the correlations decay slowly,
the traditional proof of this threshold theorem does not hold."

**Later work** (from a survey; each item read at the level stated, not re-checked by me):

* Klesse–Frank, quant-ph/0505153, PRL 95, 230503 (2005). Perfect CSS correction with a 3D bosonic
  bath `J ∝ ω^s`: scalable for `s > 2`, not for `s ≤ 2`. This is a scaling argument with all
  distances set to the maximum, and the coupling is unbounded. Not a theorem about `r^{−α}`.
* Fowler–Martinis, 1401.2466, PRA 89, 032316 (2014). Stochastic two-qubit depolarizing noise with
  probability `A p / r^n` in 2D: for `n = 2` "no threshold error rate will exist" (an elementary
  counting argument). Stochastic, not Hamiltonian.
* Hutter–Loss, 1402.3108, PRA 89, 042334 (2014). Surface code with a thermal bosonic bath; in a
  2D Ohmic bath the induced coupling decays as `1/R` and the error per qubit grows like `log L`.
  A calculation plus numerics.
* Novais–Mucciolo, 1209.2157, PRL 110, 010502 (2013), and Jouzdani–Novais–Mucciolo, 1304.2975.
  Mapping to a classical spin model; without an infrared cutoff "there is never a threshold".
  Not a theorem.
* Clader et al., 2101.11631: a global heavy-tailed rotation, not a distance decay.
* van Venrooij–Flatté, 2611.13156 (abstract only): diffuson-mediated dephasing with a `1/r²`
  kernel in 2D, "worst-case" noise growing logarithmically.

* Fellous-Asiani, Chai, Whitney, Auffèves, Ng, arXiv:2007.01966, PRX Quantum 2, 040335 (2021),
  §IV B and App. B (found by the referee, not re-read by me): couplings `‖H_ij‖ ∝ r^{−z}` with
  `z ≤ d` make `Σ_j ‖H_ij‖` grow like `N^{1−z/d}`, "noise that is too long-ranged to have a
  fault-tolerance threshold". Their basis is the AKP/Preskill upper bound, not a construction.

**Summary of the literature.** The rigorous results are sufficient conditions (`z > D`,
`D + z < 2δ`), and their authors say so. I found no rigorous no-go for Hamiltonian noise with
`z ≤ D`; the negative results are scaling arguments, mean-field mappings, numerics, or counting
for stochastic noise.

## 2. The library, to avoid duplication

* `LocalDecoder.Sweep.Circuit.bath_memory` (branch `claude/local-decoders-lean`,
  `FT/LocalDecoder/SweepingMachine/Environment/BathMemory.lean`): local noise of Aliferis–Gottesman–Preskill with a common
  finite-dimensional environment; "no direct interaction of distant qubits". Not about `z`.
* `docs/research/baths/noncommuting_bath_proof.md` (same branch, paper only): a Gaussian dephasing bath
  with Weyl operators. The vacuum condition (Q), `sup_l Σ_m 96 |⟨f_l, f_m⟩| ≤ q_v²`, is of
  Ng–Preskill type and includes `Im⟨f_l, f_m⟩`. The thermal excess may decay as any power,
  through `gaussian_memory`. The note says itself: "No gain in the condition at T = 0."
* `FT/Hamiltonian/BosonicBath/HistoryState.lean`, `FT/Hamiltonian/BosonicBath/WeylHistory.lean`: the history algebra and the kernel `Γ`. They
  are the right tools for the bath version of §3.2.

Nothing in the library or the notes addresses whether `z ≤ D` can be tolerated.

## 3. A new angle, and what it is worth

### 3.0 AKP's literal class: the necessity of z > D is trivial

AKP allow any `H_ij` that "acts collectively on the pair of qubits <ij> and on the bath". So
`H_ij = J_ij X_i ⊗ 1_j` is admissible. These terms sum to a one-body field `h_i X_i`, with
`h_i = Σ_j J_ij`, which is unbounded for `z ≤ D`. So in the literal class AKP's hypothesis (5),
`Σ_j ‖H_ij‖ t_0 < η_0`, cannot be weakened to `‖H_ij‖ ≤ δ r^{−z}` with `z ≤ D`. This is folklore,
implicit in (5) itself, and Fellous-Asiani et al. say as much. (Referee E1: an earlier version
of this note presented the ancilla construction as if it were needed here; it is not.)

**Remark (second referee, `docs/research/coherent-noise/referee_correlated_noise.md`, commit 8e9aacdb on
`claude/cubic-barrier-lean`).** This is a remark, not a result: eq. (5) is sharp because a
uniform coherent field saturates it. In AKP's class the field `Π_i e^{−iτ h_i X_i}` already comes
from `H_ij = J_ij X_i ⊗ I_j`, or from `J_ij X_i ⊗ Z_{b_ij}` with bath qubits in `|0⟩`, with no
ancillas. The ancilla version below only strengthens it to bath-free, genuinely two-qubit
couplings. It needs the scheme to have (a) the logical support idle and (b) a dense set of qubits
in known unentangled pure states in the same step; schemes can avoid both. In Preskill's model
ancillas are "closed" except inside their own gadget, which limits (b) to preparation locations.
The real open problems are those of §4.

### 3.1 Genuinely two-body couplings: mean fields from fresh ancillas (a strengthening)

The content begins in the refined class where every `H_ij` is **genuinely two-body**: traceless
on each of the two qubits, with no bath operator that could supply a one-body field.

**Lemma (exact mean field).** Let `S` and `A` be disjoint sets of qubits. Let every `j ∈ A` be in
a known pure state `|a_j⟩`, with `P_j = 2|a_j⟩⟨a_j| − 1`, which is traceless and Hermitian with
`‖P_j‖ = 1`. For `i ∈ S` let `σ_i` be a traceless Hermitian involution, for instance a Pauli. Set
`H = Σ_{i∈S} Σ_{j∈A} J_ij σ_i ⊗ P_j` with real `J_ij`. For every vector `w` with `P_j w = w` for
all `j ∈ A` (the ancillas in their states, the rest arbitrary, possibly entangled),
`e^{−iτH} w = e^{−iτ Σ_i h_i σ_i} w = Π_{i∈S} (cos(τh_i) − i sin(τh_i) σ_i) w`, with
`h_i = Σ_j J_ij`. With `τ h_i = π/2` this is `(−i)^{|S|} ⊗_{i∈S} σ_i`. A Hamiltonian `K` that
commutes with all the terms can be added; the ideal `H_S` acting on qubits outside `S ∪ A` is
one such.

**Proposition (two-body class, worst case).** Let `z ≤ D`, `δ > 0`, and qubits at distinct sites
of `ℤ^D` (sup-norm distance). Suppose that during one step of length `t_0`:

* a set `S` supports a logical Pauli `⊗_{i∈S} σ_i`, and the qubits of `S ∪ A` are idle (the ideal
  Hamiltonian acts elsewhere);
* fresh ancillas in known pure states fill a fraction `ρ` of every sup-norm shell of radius
  `k ≤ R` around every `i ∈ S`, and `R ≥ exp(θ/(ρδ t_0))` (any `z ≤ D`), or `R ≥ θ/(ρδ t_0)`
  (`z ≤ D − 1`).

Then there are couplings `0 ≤ J_ij ≤ δ |i−j|^{−z}` with `t_0 h_i = θ` for all `i ∈ S`. So a
genuinely two-body Hamiltonian, with every `‖H_ij‖ ≤ δ r^{−z}`, rotates each `σ_i` by the
prescribed angle `θ`. At `θ = π/2` it applies the logical Pauli, up to a global phase, and leaves
the ancillas unchanged. The size bound comes from the shells: a shell of radius `k` has at least
`k^{D−1}` sites, so `Σ_j r^{−z} ≥ ρ Σ_{k≤R} k^{D−1−z} ≥ ρ Σ_{k≤R} 1/k ≥ ρ log(R+1)`. The
balls of radius `R` must lie inside the system.

**What it shows.** The condition `z > D` cannot be dropped even if one-body terms are
excluded, in the worst-case class. It does **not** show that fault tolerance fails for noise
fixed in advance, or for noise without coherent mean fields. Nor does it cover schemes that
never keep a data support idle next to a dense set of known-state ancillas. Referee G1: single-
qubit gates on `S ∪ A` can be absorbed with time-dependent `P_j(t)`, and an attack spread over
several steps relaxes the idle hypothesis. Neither is formalized.

**Mixed ancillas** (referee E2 corrects the earlier `O(√ε)` claim). Take `|a_j⟩` to be the
dominant eigenvector of `ρ_j`. Then `ρ_j` is a mixture of `P_j` eigenstates, each branch is an
exact product rotation, the mean angle error is `O(ε)` (removable by rescaling), and the
fluctuation is about `(ε Σ_j J_ij²)^{1/2} t_0`. Not formalized.

### 3.2 A Gaussian bath at zero temperature (sketch, corrected)

In the dephasing Weyl model of `noncommuting_bath_proof.md`, a path acts by `W(F_n) ⋯ W(F_1)`,
latest on the left, with `W(f)W(g) = e^{−i Im⟨f,g⟩/2} W(f+g)`. An ancilla location whose sign is
the same on ket and bra cancels if it comes **after** the data (referee E3). It contributes the
full commutator phase if it comes **before**: conjugating the data displacement gives
`e^{−i Im⟨g,h⟩}`, so `θ_i = ε Σ_j c_ij z_j`, without the factor `1/2` of the earlier version
(referee E4). With orthonormal modes `e_i`, `f_i = √ε e_i` at the data and
`f_j = i √ε Σ_i c_ij e_i` at earlier ancilla locations, the data see dephasing of strength `ε`
and the coherent rotation `Π_i e^{−iθ_i Z_i}`. With `c_ij ∝ |i−j|^{−α}`, `α ≤ D`, `θ_i` is
unbounded. Each location is weak only while `ε Σ_i c_ij² ≤ ε'`, which with dense `S` needs
`2α > D` unless the ancilla coupling is split over several locations (referee G2). So: a
non-summable **commutator** part of the two-point function defeats the worst-case Gaussian class
with arbitrarily weak data locations, at least for `D/2 < α ≤ D`. Not formalized; deferred.

## 4. What remains open (as I understand it)

1. **Fixed noise.** Couplings fixed before the scheme is chosen, e.g. translation-invariant
   `J r^{−α} σ_i^a σ_j^b` with `α ≤ D` and known signs. Echo or decoupling could cancel the mean
   field; is there a threshold? This is the physically relevant form of Novais et al.'s "lower
   critical dimension" question. The construction of §3 needs the adversary to know the circuit.
2. **Unknown but non-adaptive couplings.** Is there a threshold for every fixed coupling family
   with `α ≤ D` and **zero mean field**? For example, the couplings to every fresh qubit average
   to zero, i.e. `Σ_j J_ij ⟨P_j⟩` stays bounded. Then the fluctuation part is
   `(Σ_j J_ij²)^{1/2}`, finite iff `2α > D`. Conjecture: `D/2 < α ≤ D` with bounded mean field
   is tolerable, and `α ≤ D/2` is not. This would be the analogue of separating Ng–Preskill's
   `2δ` into a mean part and a fluctuating part.
3. **The marginal case α = D with a logarithm.** In §3.1 the attack needs `log R ≳ 1/(ρδt_0)`,
   so a scheme running for time `T` on `N` qubits survives if `δ log N ≪ 1`. A rigorous "threshold
   up to size `exp(c/δ)`" statement for `z = D` seems within reach of AKP's proof with the cutoff
   made explicit. It is the rigorous form of Hutter–Loss's `log L`.

## 5. What can be proved, and a Lean estimate

* **Lemma of §3.1** (exact mean field for `σ_i ⊗ P_j` terms on a product with ancilla
  eigenstates): matrix exponentials of commuting sums, the action on a Kronecker product,
  `exp(−iθX) = cos θ − i sin θ X`. About 250 lines.
* **Lattice divergence**: `Σ_{j ∈ ℤ^D, 0 < |j|_∞ ≤ R} |j|_∞^{−z} ≥ c Σ_{k ≤ R} k^{D−1−z}`,
  unbounded for `z ≤ D`. About 150 lines.
* **Proposition of §3.1** as a statement about a single time step (the scheme enters only
  through the two hypotheses on `S` and `A`). About 150 lines. Total about 550 lines.
* **Gaussian version of §3.2**, on the Weyl/`HistoryState` machinery of the branch: about 300
  further lines, after the Weyl relation for the dephasing model is available on `main`.

No theorem of §4 is proved here.
