# Composing (c1) and (c2): the failure probability of the memory extended rectangle

This is a paper plan. No Lean has been written for it.

The goal is the actual (c2) statement for the memory extended rectangle of the phase code
(|+⟩, CZ, M_X) under coherent biased noise:

> The probability that the decoded records of the trailing error correction are wrong is at most
> ‖Σ_{Φ bad} pathOp Φ‖² ≤ κ², where κ = failBound(exRecSize, 2q_Z, 2q_X), q_Z ~ T‖H_D‖ and
> q_X ~ T‖H_O‖.

## What exists

- **(c1)** `BiasedHam.norm_sum_isBad_pathOp_le`. For location operators G_l + D_l + O_l of norm at
  most 1 in a normed algebra R, with ‖D_l‖ ≤ q_Z and ‖O_l‖ ≤ q_X, the operator
  ‖Σ_{Φ bad} pathOp Φ‖ is at most κ.
- **(c2)** `DiagCirc.MemQ.coherent_mem_sum` (records). On every record m whose decoded outcomes
  are wrong, the sum of the bath-valued runs of the good fault paths vanishes. Each good path has
  location faults diagonal on the location's qubits and at most t faulty locations.
- **(a)** `BiasedHam.exists_mul_plusProj` and `exists_plusProj_mul`. Any operator applied to a
  |+⟩ ancilla, or applied before a ⟨±| measurement of it, has the form 1 ⊗ A + Z ⊗ B.

## Steps

**P1. A concrete operator algebra with record registers** (about 250 lines).
- State space: ℓ²((Q ⊕ Reg) → Bool) ⊗ ℂ^d, with a finite bath of dimension d. The register Reg
  holds one bit per measurement.
- An X measurement is the isometry |ψ⟩ ↦ Σ_b (Π_b^X ψ) ⊗ |b⟩_reg, a register initially |0⟩
  followed by a coherent CNOT-type copy in the X basis. Every location is then a contraction.
- Use R = matrices with the L2 operator norm, as in `norm_matrix_exp_sub_exp_le`. This satisfies
  NormOneClass and NormedAlgebra.
- Lemma: projecting the register onto the record m gives exactly the branch evolveH(… m …).
  The branches of different records are orthogonal, so Σ_m ‖branch_m‖² = ‖total‖².

**P2. Good paths are diagonal circuits** (about 250 lines).
- For a CZ or wait location, G_l + D_l is block diagonal, so V_l restricted to {G, D} equals
  U_l ∘ T_l with U_l the ideal diagonal step and T_l block diagonal (T_l = U_l⁻¹(G_l + D_l)).
- pathOp over a good Φ (no O site) is then the evolveH run with location faults T_l (G-factor or
  D-factor). Here "good" means IsBad fails.
- The time order `ord`† of pathOp must match the placement (pos, ls) of `exists_rho_of_placement`.
  Prove this once for the memory rectangle by defining `ord`† from `ls`.

**P3. Composing (a) at |+⟩ preparations and X measurements** (about 200 lines).
- A preparation location acts on a fresh ancilla: V_l ∘ |+⟩ = dephOp(A, B) ∘ |+⟩, by
  `exists_mul_plusProj` with the bath as β.
- So the run equals one with a fault diagonal on the ancilla before its first step, which is the
  hypothesis form of `coherent_mem`. Measurements are dual, via `exists_plusProj_mul`.
- **Modelling choice.** At these locations the split V = G + D + O must be chosen so that G + D
  is the diagonal part. The norm bounds ‖D‖ ≤ q_Z and ‖O‖ ≤ q_X for that split are hypotheses on
  the noise model, as for CZ in `location_decomposition`. I will state them as hypotheses; they
  are not derived from a Hamiltonian.

**P4. Good on not-bad paths** (about 60 lines).
- `coherent_mem` uses count ρ ≤ |Φ| ≤ t. A not-bad Φ may have more than t dephasing sites as long
  as every ρ within Φ is Good.
- Restate the decode lemma with the hypothesis (ExRec.mem t).Good ρ in place of count ρ ≤ t. That
  hypothesis is ECGood of the trailing EC only, so the claim about the leading EC's rounds drops.
  This is right: the leading EC belongs to the previous extended rectangle.
- Ψ_good is then Σ over not-bad Φ, and it vanishes on records whose trailing-EC decoding is wrong.

**P5. The probability bound** (about 120 lines).
- Write Ψ = Ψ_good + Ψ_bad, where Ψ_bad = (Σ_{Φ bad} pathOp Φ) Ψ₀.
- On a wrong record m, Ψ(m) = Ψ_bad(m). So P(wrong) = Σ_{m wrong} ‖Ψ_bad(m)‖² ≤ ‖Ψ_bad‖², by
  P1's orthogonality, and this is at most κ²‖Ψ₀‖² by (c1).
- The final statement assumes ‖Ψ₀‖ = 1 and the fresh-ancilla conditions.

## Total and risks

The total is about 880 lines.

Risks, largest first:
1. **P1, the register isometry.** It must be built so that ‖V_l‖ ≤ 1 holds for the decomposed
   operators, not only for the sum.
2. **P3, the split at preparations and measurements.** The natural Hamiltonian model gives the
   split only for CZ and waits, which are block diagonal. At preparations and measurements it is
   an assumption.
3. **P2, matching `ord`† with the placement lists.** This is routine but long.

Not covered: the other extended rectangles (the same P2–P5 per rectangle once each is a
diagonal circuit), and (c3) (the output state and the tower).

## Revision after P1–P2

- **P1 was done by deferred measurement, not a register.** In these gadgets no qubit is touched
  after its measurement. So the run with outcomes m equals the measurement-free run (CZs and
  faults) followed by the outcome projectors (`DiagCirc.evolveH_eq_projRec`). The record branches
  are orthogonal (`DiagCirc.sum_nsq_projRec`).
- **The memory rectangle has no failure event that depends only on the records.** For an
  arbitrary input, `coherent_mem` gives only this: the decoded outcomes are the common outcomes of
  *some* ideal record of nonzero amplitude. Typically every value of the decoded outcomes is
  realised by an ideal record. The set W of wrong records is then empty, and P(W) ≤ κ² would be
  vacuous. The logical value enters only the output frame, which is part (c3).
- **The target is the X̄-measurement rectangle.** Its failure event is
  W_x = {m : majority of the X̄ rounds ≠ x + majority of the rounds of the leading EC}.
  `coherent_mx` shows that the good part vanishes on W_x.
- **The (c1) bound uses Good ρ := count ρ ≤ t.** It is applied through the general lemma
  `BiasedHam.norm_sum_isBad_le`, not through `ExRec.measX`'s own Good. `ExRec.measX`'s Good does
  not constrain the leading EC's rounds. With Good ρ := count ρ ≤ t, a path that is not bad has no
  non-dephasing fault and at most t dephasing faults, which is the hypothesis of `coherent_mx`.
- **P3 is deferred.** Faults diagonal on the ancilla at the |+⟩ preparations and X measurements
  remain an explicit hypothesis of the final theorem.

## Status at the 1450-line stop

Done, in the modules `DiagonalCircuit{Deferred,Align,ECSteps,MemAlign,AlignGen,MXAlign,OpLayer,MeasLast,MXMeasLast}`:

- Deferral of the measurements: `evolveH_eq_projRec`, with `MeasLast` for the X̄-measurement
  rectangle (`MXQ.measLast`) for any location faults diagonal on their qubits.
- Orthogonality of the record branches, and the bound on the wrong records by the bad part:
  `sum_nsq_projRec`, `sum_nsq_le_of_vanish`.
- The deferred run of the X̄-measurement rectangle is the time-ordered product of the location
  operators: `MXQ.evolveD_eq_runL`.
- The operator layer: `toR`, `locLin`, `prod_map_toR`. The noisy operator is the sum over fault
  paths (`sum_pathOp`), and a path without a non-dephasing fault is a run of location faults
  (`pathOp_eq_runL`).

Remaining, about 100 lines:

- **(C)** `ord := (timeOf M.pos (two t) M.steps.length).reverse` is nodup and covers every
  location. This follows from `lsOf_nodup`, `mem_lsOf`, the groups being disjoint for distinct k,
  and `M.pos l < M.steps.length`.
- **(D)** The final theorem, with these steps:
  1. Write Π V = Σ_Φ pathOp Φ (`sum_pathOp`).
  2. Split the sum into the paths that are not bad and the bad ones, with Good ρ := count ρ ≤ t.
  3. For each path that is not bad: no O site, at most t dephasing sites, so `pathOp_eq_runL`,
     then `MXQ.evolveD_eq_runL`, then `evolveH_eq_projRec` (with `MXQ.measLast`), then
     `coherent_mx`. Its branch vanishes on W_x.
  4. Summing (`projRec_add`) and `sum_nsq_le_of_vanish` give P(W_x) ≤ ‖Σ_bad pathOp Φ Ψ₀‖².
  5. Then `norm_sum_isBad_le` with `isLocallyBounded_pathOp` gives at most κ²‖Ψ₀‖².

The docstring of the final theorem must list the hypotheses that are not derived:
- T^D diagonal on the qubits of each location: at CZ and waits this is cited from
  `location_decomposition`; at |+⟩ and M_X it is the P3 hypothesis.
- T^G acts on the bath only.
- The output block and the ancillas of the input are fresh, and the input has logical value x.

## Later phase: a threshold for the Hamiltonian biased noise model (estimate, not started)

Aliferis and Preskill (arXiv:0710.1301) study a stochastic version of biased noise and do not
prove the Hamiltonian model; their closing paragraph says that "a more realistic Hamiltonian
biased noise model could also be analyzed". An arXiv search found no rigorous threshold for
coherent or Hamiltonian noise that is Z-diagonal up to a small off-diagonal part (an unverified
absence). Building on `DiagCirc.MXQ.prob_fail_le`, the estimate is:

- **S1.** The remaining extended rectangles as diagonal circuits, each with a
  `prob_fail_le`-type bound, reusing `FTQCLean/FT/Noise/BiasedNoise/DiagonalCircuit/AlignGen.lean`, `MeasLast`, `FTQCLean/FT/Noise/BiasedNoise/DiagonalCircuit/OpLayer.lean` and the coherent
  reduction: preparation of |0⟩ about 300 lines, preparation of |+⟩ about 400, Z measurement
  about 300, the measurement-based CNOT (Fig. 15.9 encoded, three blocks of rounds) about 800.
  Total about 1800.
- **S2.** Correctness (c3), the output state: the good part's output equals the ideal logical
  operation followed by a phase-error decoder on the output block. This needs a Hilbert-space
  decoder for the repetition-code blocks and frame tracking through the teleportation in error
  correction. About 800–1000 lines; the riskiest step (frame and decoder bookkeeping in Hilbert
  space with a bath).
- **S3.** Level reduction: either chain the extended rectangles into a one-level simulation
  theorem (about 600 lines), or put the phase code under an upper coherent tower (QCoh/Steane),
  which needs CNOT- and H-free logical Cliffords and magic states (about 2000 or more).

Total: at least 3200 lines for a one-level coherent simulation theorem, and over 5000 for a full
threshold.
