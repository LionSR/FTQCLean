# A rigorous explicit lower bound on the coherent non-Markovian leakage threshold (plan)

Status, 2026-12-25: proved in Lean in `FTQCLean/FT/Tower/Coherent/Leakage.lean`
(`QCoh.exists_level_wrongProbQ_leaky`, `QCoh.pow_sub_one_lt_of_lt`).
* It works by a simpler route than planned below. The leakage spaces and the LRU records are
  kept in the bath, so a fault-free LRU-0-Rec is the ideal location for *every* bath state, and
  the per-path wave is not needed.
* Not formalized: the embedding of the direct-sum model, and a concrete LRU circuit.

Text in the papers is data.

## The published statement

P. Aliferis and B. M. Terhal, *Fault-tolerant quantum computation for local leakage faults*,
quant-ph/0511065 (QIC 7 (2007) 139).

* **Model, §2.** "There is an extension of each `H_S[i]`, `H_Sext[i] = H_S[i] ⊕ H_L[i]` so that
  `H_L[i]` is the leakage space of qubit `i`."
  * Leakage is the Hamiltonian `H_leak(t) = H_SL(B)(t) + H_L(t)`, coupling system, leakage spaces
    and possibly a bath.
  * It is local: `H_SL(B)(t) = Σ_α H_SL(B),α(t)`.
  * Each location acts as `U[i] = U_0[i] + E[i]` with `‖E‖ ≤ ε ≡ ε_reg + ε_leak`.
  * Two variants: separate baths per qubit, as in Terhal–Burkard, or one common bath, as in AGP.
* **LRUs, §3.** "LRUs, when executed without faults themselves, guarantee that (a) if their input
  is in the system-space then the identity operation is performed, and (b) if their input in the
  leakage-space, then their output is some state in the system-space."
* **Theorem 1.** "let ε be smaller than the threshold error strength `ε_c ≡ (eAα)^{-1}` where `α`
  is the maximum number of locations inside a LRU-0-Rec and `A` is the maximum number of pairs of
  LRU-0-Recs inside any LRU-1-exRec."
* **The number, §3.** "if leakage reduction is achieved via teleportation then `r = 6` … This
  implies that the threshold is diminished by at most a factor of 13 … For example, for [[7,1,3]]
  the threshold lower bound for a probabilistic model³ `Pc ≥ 2.73 × 10−5` would be modified to a
  lower-bound of `Pc ≥ 2.1 × 10−6`."
* **Footnote 3.** "For a coherent non-Markovian error-model this lower-bound has not been
  rigorously established in [AGP06]."

So no explicit number is established for the coherent, non-Markovian leakage model, and I found
none in later work up to 2026. Suchara–Cross–Gambetta 1410.8562 is Monte Carlo with a stochastic
model.

**The target:** a rigorous explicit lower bound on the coherent non-Markovian leakage threshold,
which A–T state was not established. This is not an improvement of their number: theirs is for a
probabilistic model, ours bounds an amplitude.

## (iii) The Hilbert-space model

* **Qubits.** Each physical qubit `i` has the local space `ℂ² ⊕ ℂ^ℓ`, the system part `ℂ²` and
  the leakage part `ℂ^ℓ`. The register is their tensor product. There is a bath `B`, any complex
  inner product space, shared by all locations as in the library's `QCoh.QNoise`.
* **Ideal gates.** An ideal gate on qubits `x` is any unitary `Ũ` on `⊗_{i∈x} (ℂ² ⊕ ℂ^ℓ)` that
  maps the system subspace `⊗ ℂ²` to itself, acts there as the ideal gate, and acts arbitrarily
  on states with a leaked input. A–T's point is that the circuit design cannot control that
  action.
* **Preparation** produces a system state. **Measurement** of a leaked qubit gives some outcome.
  Following A–T §3.1, it is "an ideal LRU followed by another measurement on the qubit output from
  the LRU".
* **The ideal coherent LRU.** On one qubit it is an isometry
  `Λ : (ℂ² ⊕ ℂ^ℓ) ⊗ |0⟩_syn → ℂ² ⊗ Syn` with `Λ(ψ ⊗ |0⟩) = ψ ⊗ σ₀` for every system `ψ`, with
  `σ₀` fixed. Leaked inputs are sent anywhere in `ℂ² ⊗ Syn`. A–T build it as coherent
  teleportation with controlled corrections; here it is the definition, and any implementation
  with (a) and (b) will do.
* **Physical LRU.** The fault-free physical LRU circuit (teleportation, `r = 6` locations,
  ancillas included) acts as some ideal LRU. That is the definition of an LRU, as in A–T, not an
  extra hypothesis. The LRU's ancilla qubits are not qubits of the tower circuit; in the reduced
  model they belong to the bath.
* **Noise.** Every fine location `l` (a gate, an LRU location, a preparation or a measurement)
  acts as `Ũ_l ⊗ A_l + E_l` on its qubits' extended spaces and the bath, with `‖E_l‖ ≤ ε`. The
  leakage coupling is part of `E_l`. Fine locations are contractions.
* **LRU-0-Recs.** Every gate of the library's Clifford tower circuit at level `L` is preceded by
  an LRU on each input. The LRU-0-Rec of a gate has at most `α` fine locations: `13` for
  two-qubit gates with teleportation LRUs, `7` for one-qubit gates, `1` for preparations and
  measurements.

## The reduction (A–T Lemma 2) in this model

For a fine fault path, call the set of LRU-0-Recs containing a fault its *coarse fault path* `Φ`.
On each wire, insert `Λ†Λ = 1` before every bad LRU-0-Rec. Then propagate the left `Λ` to the
left through the good LRU-0-Recs, using correctness (a), until it reaches the previous bad
LRU-0-Rec on that wire (A–T §3.1, eq. (9)). For each coarse path `Φ` this gives an identity:

```
Σ_{fine paths with coarse path Φ} W_fine = Λ_out ∘ W'_Φ ∘ Λ_in†
```

* `W_Φ'` is an evolution of the tower circuit, ideal at every coarse location outside `Φ`.
* At each `b ∈ Φ` it applies the operator `Λ ∘ (LRU-0-Rec) ∘ Λ†` on the qubits of `b`, on the
  syndrome register of the previous bad Rec on each wire, and on the bath.

The weights `W'` then have the three properties that the library's tower proof uses, and only
those:

1. `Σ_Φ W'_Φ` is the reduced evolution, unitarily equivalent to the leaky one on the readout
   (`Λ` is an isometry, and the final readout is a measurement).
2. **Locally bounded with rate `q' = (1 + ε)^α − 1`.** This is a coarse-graining lemma, true for
   any locally bounded weight and disjoint blocks `B_b`:
   `‖Σ_{Φ meets every B_b, b ∈ S} W Φ‖ ≤ ∏_{b∈S} (∏_{l∈B_b} (1 + ε_l) − 1)`.
   The proof expands `[Φ ∩ B ≠ ∅] = Σ_{∅≠T⊆B} (−1)^{|T|+1} [T ⊆ Φ]` and uses the superset bounds,
   as in `norm_sum_nonempty_le`. Conjugation by the isometries `Λ` does not increase norms.
3. **Span property.** `W'_Φ ψ₀` lies in the span of Pauli-fault circuits supported on `Φ`,
   because the operator at each `b ∈ Φ` acts only on the qubits of `b` and the bath. This is the
   statement `QNoise.bornLaw_pos_of_pathOp_ne_zero` uses. The library proves it from
   `IsLocalFault` for a fixed family; the same proof works per path.

## The answers to (i) and (ii)

* **(i) Badness stays local, including Procedure 14.1's truncation.** The truncation and the
  exploration act on the *coarse* circuit, which is the library's tower circuit itself. The tower
  proof uses the noise only through properties 1–3. Its `wrongProbQ_tower_le_exact` takes
  `QNoise` only to get them (`sum_pathOp_and_isLocallyBounded`,
  `bornLaw_pos_of_pathOp_ne_zero`). So nothing in the counting changes.
* **(ii) The tower hosts the LRUs without changing the counting.** LRU-0-Recs replace the tower's
  0-locations one for one, and the LRU ancillas go into the bath. The number of locations per
  exRec, `A = 810`, is unchanged; only the rate per location becomes `q'`. One refactor is
  needed: a weights version of `wrongProbQ_tower_le_exact`, taking any `W` with properties 1–3 in
  place of `QNoise`. This is the same proof with `N.pathOp` abstracted.

## The constant

* `q' = (1 + ε)^α − 1 < 1/cohX`, with `cohX = 327645 · 2601/2500 · 101/100`, gives the threshold
  `ε < (1 + 1/cohX)^{1/α} − 1`.
* For `α = 13` (teleportation LRUs, two-qubit gates) this is **`ε < 2.234 × 10⁻⁷`** (amplitude),
  about `1/(13 · cohX)`.
* The theorem would state the exact condition `(1 + ε)^13 − 1 < 1/cohX`, not the decimal.

## Not covered, and risks

* A–T's stretched LRU-0-Recs (§4) and their graph-state variant (§5) are not covered.
* The constant is an amplitude bound for the library's Steane–Clifford tower with `A = 810`. It
  is not for A–T's [[7,1,3]] gadgets with their `A`.
* **Risk 1.** The wave rewriting (Lemma 2) is the main work. It needs the extended register
  space, the isometries `Λ`, and an induction over the circuit that tracks, per wire, the last bad
  Rec.
* **Risk 2.** The library's register model (`Cfg D.L D.Q`, computational-basis cells) must be
  extended to `ℂ² ⊕ ℂ^ℓ` per qubit and related to the system model by the `Λ`'s.

Estimated size:
* the weights refactor, about 150 lines;
* the coarse-graining lemma, about 100;
* the leaky model and the wave, about 800–1200;
* the assembly, about 150.

The total is about 1300–1600 lines, so it needs checkpoints. A first stop would come after the
refactor and the coarse-graining lemma, about 250 lines, which are useful on their own: a tower
theorem for any locally bounded noise with the span property.
