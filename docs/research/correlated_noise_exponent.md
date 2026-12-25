# Fault tolerance under power-law correlated noise: the exponent α ≤ D

Status: paper only, nothing in Lean. Quotes were read through a fetch tool, from the arXiv HTML of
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

**Summary of the literature.** The rigorous results are sufficient conditions (`z > D`,
`D + z < 2δ`), and their authors say so. I found no rigorous no-go for Hamiltonian noise with
`z ≤ D`; the negative results are scaling arguments, mean-field mappings, numerics, or counting
for stochastic noise.

## 2. The library, to avoid duplication

* `LocalDecoder.Sweep.Circuit.bath_memory` (branch `claude/local-decoders-lean`,
  `FT/Sweep/BathMemory.lean`): local noise of Aliferis–Gottesman–Preskill with a common
  finite-dimensional environment; "no direct interaction of distant qubits". Not about `z`.
* `docs/research/noncommuting_bath_proof.md` (same branch, paper only): a Gaussian dephasing bath
  with Weyl operators. The vacuum condition (Q), `sup_l Σ_m 96 |⟨f_l, f_m⟩| ≤ q_v²`, is of
  Ng–Preskill type and includes `Im⟨f_l, f_m⟩`. The thermal excess may decay as any power,
  through `gaussian_memory`. The note says itself: "No gain in the condition at T = 0."
* `FT/HistoryState.lean`, `FT/WeylHistory.lean`: the history algebra and the kernel `Γ`. They
  are the right tools for the bath version of §3.2.

Nothing in the library or the notes addresses whether `z ≤ D` can be tolerated.

## 3. A new angle: the condition z > D is necessary in the worst-case model

The threshold theorems quantify over **all** Hamiltonians obeying the norm bounds. In that class
the answer for `z ≤ D` is negative, by an exact construction that uses the fresh ancillas the
schemes assume ("'pretty good' fresh ancillas can be prepared at any time").

### 3.1 Direct couplings (AKP's class)

**Lemma (exact mean field).** Let `S` be a set of qubits and `A` a disjoint set. Let each
`j ∈ A` be in a known pure state `|a_j⟩`, with `P_j = 2|a_j⟩⟨a_j| − 1`, so `‖P_j‖ = 1` and
`P_j |a_j⟩ = |a_j⟩`. Let `H = Σ_{i∈S} Σ_{j∈A} J_ij X_i ⊗ P_j` with real `J_ij`. The terms
commute, because the supports of `X_i` and `P_j` are disjoint and `X_i` commutes with `X_{i'}`.
Then for every state `|ψ⟩` of the other qubits,
`e^{−iτH} (|ψ⟩ ⊗ ⊗_j |a_j⟩) = (Π_{i∈S} e^{−iτ h_i X_i} |ψ⟩) ⊗ ⊗_j |a_j⟩`,
with `h_i = Σ_j J_ij`. With `τ h_i = π/2` this applies `Π_{i∈S} (−i X_i)` and leaves the ancillas
unchanged.

**Proposition (no threshold for z ≤ D, worst case).** Fix any `δ > 0` and `z ≤ D`, and qubits on
`ℤ^D`. Suppose a scheme has, at some time step of length `t_0`:

* a set `S` that supports a logical Pauli `⊗_{i∈S} σ_i` (replace `X_i` by `σ_i` in the lemma),
  with the qubits of `S` idle during that step;
* a set `A` of idle qubits in known pure states with
  `Σ_{j∈A} δ |i − j|^{−z} t_0 ≥ π/2` for every `i ∈ S`.

Then the Hamiltonian `H_ij = J_ij X_i ⊗ P_j` with `0 ≤ J_ij ≤ δ|i−j|^{−z}`, scaled so that
`t_0 h_i = π/2`, is admissible in AKP's model (each `H_ij` acts on the pair `ij` only, and
`‖H_ij‖ ≤ δ/|i−j|^z`). It applies the logical Pauli exactly, without any syndrome.

If fresh ancillas occupy a positive density `ρ` of sites around every qubit, the sum over a ball
of radius `R` is at least `c ρ δ t_0 Σ_{r ≤ R} r^{D−1−z}`. This is `≈ R^{D−z}` for `z < D` and
`≈ log R` for `z = D`. So the second condition holds once the system is larger than a constant
`R_0(δ, ρ, t_0)` for `z < D`, or `exp(O(1/(ρδ t_0)))` for `z = D`. Hence no `δ_0 > 0` works for
all system sizes: AKP's condition `z > D` is **sharp** for their worst-case class. For mixed
ancillas of fidelity `1 − ε`, the same Hamiltonian errs by `O(√ε)` per qubit of `S` (a standard
perturbation bound), so the conclusion is robust.

What this does **not** say: nothing about noise that is fixed in advance (not tailored to the
circuit), nor about schemes that never keep a dense set of qubits in known states. Removing
entropy needs fresh qubits (Aharonov–Ben-Or–Impagliazzo–Nisan), but their density near the data
could vanish, and the construction needs `Σ_j r^{−z}` over them to diverge.

### 3.2 A Gaussian bath at zero temperature (Ng–Preskill's class)

In the dephasing Weyl model of `noncommuting_bath_proof.md`, location `l` with system sign `z_l`
acts as `W(z_l f_l)`, and `W(f)W(g) = e^{−i Im⟨f,g⟩/2} W(f+g)`. Take orthonormal bath modes
`e_i`, `i ∈ S`. Set `f_i = √ε e_i` at the data locations and, at the ancilla locations,
`f_j = i √ε Σ_i c_ij e_i`, with the ancilla locations after the data locations in time. Then:

* `Re⟨f_i, f_j⟩ = 0`, `Im⟨f_i, f_j⟩ = ε c_ij`, and `⟨f_i, f_{i'}⟩ = ε δ_{ii'}`.
* Ancillas in `Z` eigenstates have the same sign on ket and bra. So their displacement is common
  to both, and decoheres nothing.
* What remains on the data is the dephasing of strength `ε` at each location, times the
  coherent rotation `Π_i e^{−iθ_i Z_i}`, with `θ_i = (ε/2) Σ_j c_ij z_j`.

Every location is weak: `‖f_l‖² ≤ ε max(1, Σ_i c_ij²)`. But with `c_ij ∝ |i−j|^{−α}` and
`α ≤ D`, `θ_i` reaches `π/2` on large systems, and a logical `Z` is applied. So a zero-temperature
Gaussian bath whose two-point function has a non-summable **imaginary (commutator) part** defeats
any scheme with fresh ancillas, although each location is arbitrarily weak.

This matches the known conditions: Ng–Preskill's `ε²` and (Q) of the library note both sum
`|Δ|`, including the commutator, and are violated here. It also explains why the classical
(thermal-excess) part can be any power in the library note: a classical field has no commutator.
So the slow-decay obstruction is **coherent**. For the worst-case Gaussian class, the honest
condition is summability of the commutator part. The symmetric part may decay as any power
under the hypotheses of `gaussian_memory`.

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

* **Lemma of §3.1** (exact mean field for commuting `X_i ⊗ P_j` terms on a product with ancilla
  eigenstates): matrix exponentials of commuting sums, the action on a Kronecker product,
  `exp(−iθX) = cos θ − i sin θ X`. About 250 lines.
* **Lattice divergence**: `Σ_{j ∈ ℤ^D, 0 < |j|_∞ ≤ R} |j|_∞^{−z} ≥ c Σ_{k ≤ R} k^{D−1−z}`,
  unbounded for `z ≤ D`. About 150 lines.
* **Proposition of §3.1** as a statement about a single time step (the scheme enters only
  through the two hypotheses on `S` and `A`). About 150 lines. Total about 550 lines.
* **Gaussian version of §3.2**, on the Weyl/`HistoryState` machinery of the branch: about 300
  further lines, after the Weyl relation for the dephasing model is available on `main`.

No theorem of §4 is proved here.
