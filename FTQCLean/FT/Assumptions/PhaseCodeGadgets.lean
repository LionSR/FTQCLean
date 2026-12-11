/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.BiasGadgets

/-!
# Gadgets of the phase repetition code: the ideal circuits

Gottesman's Section 15.7.2 builds the logical gadgets of the phase repetition code from
bias-preserving operations only: preparation of `|+⟩`, measurement of `X`, diagonal gates such as
`C-Z`, and Pauli-frame updates. This file treats the gadgets without faults, with the stabilizer
frames of `FTQCLean.Clifford.Frame` (Procedure 6.3 for the Clifford gates, Theorem 6.6 for the
measurements). Every frame is computed exactly and checked by `decide`. The fault-tolerance
analysis under phase errors, and the threshold surface it gives, are in
`FTQCLean.FT.Assumptions.PhaseCodeThreshold`.

The 3-qubit phase code has stabilizer `⟨X₀X₁, X₁X₂⟩` and logical operators `X̄ = Z₀Z₁Z₂`,
`Z̄ = X₀` (`phaseCodeFrame`). To follow a logical qubit through a measurement of a logical
operator, the frames carry a reference qubit `R` maximally entangled with it: the stabilizer
contains `X̄ X_R` and `Z̄ Z_R`, and a gadget acts on the logical qubit as a Pauli or Clifford
operation exactly when these two generators are mapped accordingly.

**Phase errors under bias-preserving gates.** A phase error `Z^v` is fixed by every `C-Z`
(`cz_ofZ`), mapped to a phase error by a `CNOT` (`cnot_ofZ`), and flips the outcome of the
measurement of `X_w` exactly when `v w = 1` (`commute_X_ofZ_iff`). So in a circuit of `C-Z`
gates the Pauli frame of phase faults is the sum of the faults (`zFrame_eq`), and an `X`
measurement is flipped by the faults on its qubit (`inner_zFrame_X`): phase faults never
propagate. A Pauli-frame update changes the sign of a phase error only (`inner_ofZ`).

**Figure 15.8, logical `X` measurement.** Three `C-Z` gates from the data qubits to an ancilla in
`|+⟩` map `X_a` to `X̄ X_a` (`czLayer_X_anc`), so measuring the ancilla in the `X` basis measures
`X̄`. With outcome `(-1)^b` the stabilizer contains `(-1)^b X̄` and `(-1)^b X_R`
(`xMeasFrame_eq`, `xMeasFrame_logical`): the data is projected onto the `X̄` eigenstate and the
measurement is non-destructive. After the ancilla is reset, a repetition of the measurement gives
the same outcome with certainty (`xMeasFrame_repeat`). The same works for `X̄ ⊗ X̄` on two blocks
(`ecFrame1_logical`).

**Logical `|+⟩` (p. 302).** Transversal `|+⟩` is the logical `|0⟩`; the `X̄` measurement leaves
`(-1)^b X̄`, and absorbing `Z̄ = X₀` into the Pauli frame when `b = 1` gives `+X̄` for both
outcomes (`plusFrame_eq`, `plusFrame_logical`).

**Phase-code error correction (p. 302).** A Knill-type gadget based on one-bit teleportation:
an ancilla block in the logical `|0⟩` (transversal `|+⟩`), a non-destructive measurement of
`X̄ ⊗ X̄` (six `C-Z` gates to one `|+⟩` ancilla), and a transversal `X` measurement of the data
block (which measures `Z̄` and the syndrome). With outcomes `(-1)^m` and `(-1)^{m'}` the logical
qubit is on the ancilla block up to the logical Pauli `Z̄^m X̄^{m'}`: the four outcomes give
`I`, `Z̄`, `X̄` and `Ȳ` (`ecFrame2_logical`); after the update of the Pauli frame it is teleported
exactly (`ecFrame_eq`, `ecFrame_logical`). The other data outcomes are then determined
(`ecFrame2_repeat`).

**Logical CNOT (p. 302).** The transversal `CNOT` from the second block to the first is the
logical `CNOT` from the first block to the second (`revCnotFrame_eq`).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (Figure 15.8, pp. 301-302); Section 6.2 (Procedure 6.3, Theorem 6.6) for the
stabilizer rules; Section 12.5.2 for Pauli frames; Figure 13.6 for one-bit teleportation.

## Main definitions

* `PhaseCodeGadgets.zFrame`: the Pauli frame of phase faults inserted in a circuit.
* `PhaseCodeGadgets.phaseCodeFrame`: the 3-qubit phase code.
* `PhaseCodeGadgets.czLayer`, `PhaseCodeGadgets.xMeasFrame`: Figure 15.8.
* `PhaseCodeGadgets.plusFrame`: logical `|+⟩` preparation.
* `PhaseCodeGadgets.ecLayer`, `PhaseCodeGadgets.ecFrame1`, `PhaseCodeGadgets.ecFrame2`,
  `PhaseCodeGadgets.ecFrame`: the error-correction gadget.
* `PhaseCodeGadgets.revCnot`, `PhaseCodeGadgets.cnotCodeFrame`: the logical `CNOT`.

## Main statements

* `PhaseCodeGadgets.cz_ofZ`, `PhaseCodeGadgets.cnot_ofZ`, `PhaseCodeGadgets.zFrame_eq`,
  `PhaseCodeGadgets.inner_zFrame_X`, `PhaseCodeGadgets.inner_ofZ`: phase faults do not propagate
  through `C-Z`, and frame updates keep them phase errors.
* `PhaseCodeGadgets.czLayer_X_anc`, `PhaseCodeGadgets.xMeasFrame_logical`,
  `PhaseCodeGadgets.xMeasFrame_repeat`: Figure 15.8.
* `PhaseCodeGadgets.plusFrame_logical`: logical `|+⟩`.
* `PhaseCodeGadgets.ecFrame1_logical`, `PhaseCodeGadgets.ecFrame2_logical`,
  `PhaseCodeGadgets.ecFrame_logical`: error correction by one-bit teleportation.
* `PhaseCodeGadgets.revCnotFrame_eq`: the logical `CNOT`.
-/

open GenPauli PauliAut BiasGadgets

namespace PhaseCodeGadgets

/-! ### Phase errors under diagonal gates -/

section ZType

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Phase errors multiply by adding their patterns. -/
theorem ofZ_mul_ofZ (u v : ι → F2) : (ofZ u * ofZ v : Pauli ι) = ofZ (u + v) := by
  ext1 <;> simp

/-- **Phase errors pass through `C-Z` unchanged** (Gottesman, Section 15.7.2, p. 302: "There are
only phase errors, which cannot propagate through a `C-Z` gate"). -/
theorem cz_ofZ (a b : ι) (h : a ≠ b) (v : ι → F2) : cz a b h (ofZ v) = ofZ v :=
  cz_apply_of_eq_zero a b h rfl rfl

/-- **The `CNOT` maps phase errors to phase errors**: a `Z` on the target is copied to the
control, a `Z` on the control stays. This is the propagation rule behind the transversal `CNOT`
of the phase code, for a physical `CNOT` that preserves the bias. -/
theorem cnot_ofZ (c t : ι) (h : c ≠ t) (v : ι → F2) :
    cnot c t h (ofZ v) = ofZ (Function.update v c (v c + v t)) := by
  ext1
  · funext i
    by_cases hi : i = t <;> simp [Pauli.cnotFun, hi]
  · rfl
  · rfl

/-- A phase error `Z^v` anticommutes with `X_w` exactly when `v w = 1`: only phase errors on the
measured qubit flip an `X` measurement. -/
theorem commute_X_ofZ_iff (w : ι) (v : ι → F2) : Commute (X w : Pauli ι) (ofZ v) ↔ v w = 0 := by
  rw [Pauli.commute_iff]
  simp [Symp.form, GenPauli.toSymp, X]

/-- The Pauli frame of phase faults `e s` occurring before the gates `φ s` of a circuit:
`f_{s+1} = φ_s (Z^{e_s} f_s)` (the frame of `BiasGadgets.frame_succ_of_aut`). -/
def zFrame (φ : ℕ → PauliAut ι) (e : ℕ → ι → F2) : ℕ → Pauli ι
  | 0 => 1
  | s + 1 => φ s (ofZ (e s) * zFrame φ e s)

omit [DecidableEq ι] in
/-- **Phase faults accumulate without propagating.** If every gate fixes the phase errors (as
the `C-Z` gates do, `cz_ofZ`), the Pauli frame after `T` steps is the phase error `Z^v` with `v`
the sum of the faults. -/
theorem zFrame_eq {φ : ℕ → PauliAut ι} (hφ : ∀ s v, φ s (ofZ v) = ofZ v) (e : ℕ → ι → F2)
    (T : ℕ) : zFrame φ e T = ofZ (∑ s ∈ Finset.range T, e s) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [zFrame, ih, ofZ_mul_ofZ, hφ, Finset.sum_range_succ, add_comm]

/-- **An `X` measurement after a circuit of diagonal gates is flipped by the faults on its
qubit**: measuring `X_w` on the actual state measures `(-1)^c X_w` on the ideal state, with `c`
the number of faults on the qubit `w` modulo `2` (with `BiasGadgets.inner_frame_apply`). -/
theorem inner_zFrame_X {φ : ℕ → PauliAut ι} (hφ : ∀ s v, φ s (ofZ v) = ofZ v) (e : ℕ → ι → F2)
    (T : ℕ) (w : ι) :
    inner (zFrame φ e T)⁻¹ (X w) = Pauli.signed (∑ s ∈ Finset.range T, e s w) (X w) := by
  rw [inner_frame_apply, zFrame_eq hφ]
  have h := commute_X_ofZ_iff w (∑ s ∈ Finset.range T, e s)
  rw [Finset.sum_apply] at h
  rcases F2.eq_zero_or_eq_one (∑ s ∈ Finset.range T, e s w) with h0 | h1
  · have hc := (h.2 h0).symm
    simp [hc, h0]
  · have hc : ¬ Commute (ofZ (∑ s ∈ Finset.range T, e s) : Pauli ι) (X w) := fun hc => by
      simp [h.1 hc.symm] at h1
    simp [hc, h1]

omit [DecidableEq ι] in
/-- **A Pauli-frame update keeps phase errors phase errors** (Gottesman, Section 15.7.2,
p. 302: "a Pauli update simply adds a global phase to existing Pauli errors"): conjugating a
phase error by any Pauli operator, such as the non-diagonal `Z̄ = X₀` of the phase code, only
changes its sign. -/
theorem inner_ofZ (Q : Pauli ι) (v : ι → F2) :
    inner Q (ofZ v) = ofZ v ∨ inner Q (ofZ v) = -ofZ v := by
  by_cases h : Commute Q (ofZ v)
  · exact Or.inl (inner_apply_of_commute h)
  · exact Or.inr (inner_apply_of_not_commute h)

end ZType

/-! ### Validity of frames by dual vectors -/

section Dual

variable {ι ρ : Type*} [Fintype ι] [Finite ρ] [DecidableEq ρ]

/-- Generators with a dual family (a Pauli operator anticommuting with exactly one generator for
each generator) are independent. -/
theorem linearIndependent_of_dual (v w : ρ → Pauli ι)
    (h : ∀ i j, Symp.form (v i).toSymp (w j).toSymp = if i = j then 1 else 0) :
    LinearIndependent F2 fun i => (v i).toSymp := by
  cases nonempty_fintype ρ
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 := congrArg (fun u => Symp.form u (w j).toSymp) hg
  simpa [map_sum, LinearMap.sum_apply, h] using h1

end Dual

/-! ### The phase code and Figure 15.8 -/

section XMeas

/-- The 3-qubit phase code: stabilizer `⟨X₀X₁, X₁X₂⟩`, `X̄ = Z₀Z₁Z₂`, `Z̄ = X₀` (Gottesman,
Section 15.7.2, p. 302: "The logical `X` operator for this code is `Z ⊗ Z ⊗ Z`", and
"`Z̄ = X ⊗ I ⊗ I`"). -/
def phaseCodeFrame : StabFrame (Fin 3) (Fin 2) (Fin 1) :=
  ⟨![X 0 * X 1, X 1 * X 2], ![Z 0 * Z 1 * Z 2], ![X 0]⟩

theorem isValid_phaseCodeFrame : phaseCodeFrame.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  exact linearIndependent_of_dual _ ![Z 0, Z 2] (by decide)

/-- The three `C-Z` gates of Figure 15.8, from the data qubits `0, 1, 2` to the ancilla `3`, on
five qubits (the fifth is the reference qubit). -/
def czLayer : PauliAut (Fin 5) :=
  cz 0 3 (by decide) * cz 1 3 (by decide) * cz 2 3 (by decide)

/-- **The circuit of Figure 15.8 measures `X̄`**: the three `C-Z` gates map the `X` of the ancilla
to `X̄ ⊗ X`, so an `X` measurement of the ancilla, prepared in `|+⟩`, after the gates is a
measurement of `X̄` before them. -/
theorem czLayer_X_anc : czLayer (X 3) = Z 0 * Z 1 * Z 2 * X 3 := by
  decide

/-- The `C-Z` gates of Figure 15.8 fix every phase error: no propagation from the ancilla to the
data, or back. -/
theorem czLayer_ofZ (v : Fin 5 → F2) : czLayer (ofZ v) = ofZ v := by
  simp only [czLayer, PauliAut.mul_apply, cz_ofZ]

/-- The frame before Figure 15.8: a logical qubit of the phase code (qubits `0, 1, 2`) maximally
entangled with the reference qubit `4` (generators `X̄ X_R`, `Z̄ Z_R`), and the ancilla `3` in
`|+⟩`. -/
def xMeasFrame0 : StabFrame (Fin 5) (Fin 5) (Fin 0) :=
  ⟨![X 0 * X 1, X 1 * X 2, Z 0 * Z 1 * Z 2 * X 4, X 0 * Z 4, X 3], ![], ![]⟩

theorem isValid_xMeasFrame0 : xMeasFrame0.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  exact linearIndependent_of_dual _ ![Z 0 * X 4, Z 2, Z 4, X 4, Z 3] (by decide)

/-- The frame after the `C-Z` gates and the `X` measurement of the ancilla with outcome `(-1)^b`
(the generator `Z̄ Z_R`, which anticommutes with the measured operator, is replaced). -/
def xMeasFrame (b : F2) : StabFrame (Fin 5) (Fin 5) (Fin 0) :=
  (xMeasFrame0.map czLayer).measure (X 3) 3 b

theorem isValid_xMeasFrame (b : F2) : (xMeasFrame b).IsValid :=
  (isValid_xMeasFrame0.map _).measure (by decide) (by decide) b

theorem xMeasFrame_eq (b : F2) :
    (xMeasFrame b).gen = ![X 0 * X 1, X 1 * X 2, Z 0 * Z 1 * Z 2 * X 4, Pauli.signed b (X 3),
      Z 0 * Z 1 * Z 2 * X 3] := by
  revert b
  decide

/-- **Figure 15.8 is a non-destructive measurement of `X̄`** (Gottesman, Section 15.7.2, p. 302).
After the measurement with outcome `(-1)^b` the stabilizer contains `(-1)^b X̄` and `(-1)^b X_R`:
the logical qubit is projected onto the eigenstate of `X̄` with eigenvalue `(-1)^b`, the
reference qubit with it, and the code stabilizer is untouched. -/
theorem xMeasFrame_logical (b : F2) :
    (xMeasFrame b).gen 3 * (xMeasFrame b).gen 4 = Pauli.signed b (Z 0 * Z 1 * Z 2) ∧
      (xMeasFrame b).gen 2 * (xMeasFrame b).gen 3 * (xMeasFrame b).gen 4 =
        Pauli.signed b (X 4) ∧
      (xMeasFrame b).gen 0 = X 0 * X 1 ∧ (xMeasFrame b).gen 1 = X 1 * X 2 := by
  revert b
  decide

/-- **Repetition gives the same outcome** (Gottesman, Section 15.7.2, p. 302: "we can repeat the
procedure for greater certainty"). After the ancilla is reset to `|+⟩` (the correction `Z` on it
when `b = 1`) and the `C-Z` gates are applied again, `(-1)^b X` of the ancilla is a stabilizer
generator: a second `X` measurement of the ancilla gives `(-1)^b` with certainty. -/
theorem xMeasFrame_repeat (b : F2) :
    (((xMeasFrame b).map (inner (ifOne b (Z 3)))).map czLayer).gen 4 = Pauli.signed b (X 3) := by
  revert b
  decide

end XMeas

/-! ### Logical `|+⟩` preparation -/

section Plus

/-- The three `C-Z` gates of Figure 15.8 on four qubits (no reference qubit). -/
def czLayer4 : PauliAut (Fin 4) :=
  cz 0 3 (by decide) * cz 1 3 (by decide) * cz 2 3 (by decide)

/-- The frame of the logical `|0⟩` of the phase code (transversal `|+⟩`) and the ancilla in
`|+⟩`: stabilizer `⟨X₀, X₁, X₂, X₃⟩`. -/
def plusFrame0 : StabFrame (Fin 4) (Fin 4) (Fin 0) := ⟨![X 0, X 1, X 2, X 3], ![], ![]⟩

theorem isValid_plusFrame0 : plusFrame0.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  exact linearIndependent_of_dual _ ![Z 0, Z 1, Z 2, Z 3] (by decide)

/-- The logical `|+⟩` preparation (Gottesman, Section 15.7.2, p. 302): the logical `X̄`
measurement of Figure 15.8 on the logical `|0⟩`, with outcome `(-1)^b`, followed by the update
of the Pauli frame by `Z̄ = X₀` when `b = 1`. -/
def plusFrame (b : F2) : StabFrame (Fin 4) (Fin 4) (Fin 0) :=
  ((plusFrame0.map czLayer4).measure (X 3) 0 b).map (inner (ifOne b (X 0)))

theorem isValid_plusFrame (b : F2) : (plusFrame b).IsValid :=
  ((isValid_plusFrame0.map _).measure (by decide) (by decide) b).map _

theorem plusFrame_eq (b : F2) :
    (plusFrame b).gen = ![Pauli.signed b (X 3), X 0 * X 1, X 0 * X 2,
      Pauli.signed b (Z 0 * Z 1 * Z 2 * X 3)] := by
  revert b
  decide

/-- **Logical `|+⟩` by measurement and the Pauli frame** (Gottesman, Section 15.7.2, p. 302).
For both outcomes, after the frame update the stabilizer contains `X₀X₁`, `X₀X₂` and `+X̄`: the
data block is in the logical `|+⟩`, and the ancilla is left in `(-1)^b X`. Without the update
the outcome `b = 1` leaves `-X̄`, the logical `|-⟩`. -/
theorem plusFrame_logical (b : F2) :
    (plusFrame b).gen 0 * (plusFrame b).gen 3 = Z 0 * Z 1 * Z 2 ∧
      (plusFrame b).gen 1 = X 0 * X 1 ∧ (plusFrame b).gen 2 = X 0 * X 2 ∧
      ((plusFrame0.map czLayer4).measure (X 3) 0 b).gen 0 *
        ((plusFrame0.map czLayer4).measure (X 3) 0 b).gen 3 =
          Pauli.signed b (Z 0 * Z 1 * Z 2) := by
  revert b
  decide

end Plus

/-! ### Error correction by one-bit teleportation -/

section EC

/-- The six `C-Z` gates of the `X̄ ⊗ X̄` measurement: from the data block `0, 1, 2` and the
ancilla block `3, 4, 5` to the measurement ancilla `6` (the qubit `7` is the reference). -/
def ecLayer : PauliAut (Fin 8) :=
  cz 0 6 (by decide) * cz 1 6 (by decide) * cz 2 6 (by decide) * cz 3 6 (by decide) *
    cz 4 6 (by decide) * cz 5 6 (by decide)

/-- The six `C-Z` gates map the `X` of the measurement ancilla to `X̄ ⊗ X̄ ⊗ X`. -/
theorem ecLayer_X_anc : ecLayer (X 6) = Z 0 * Z 1 * Z 2 * Z 3 * Z 4 * Z 5 * X 6 := by
  decide

/-- The frame before error correction: the data block (qubits `0, 1, 2`) holds a logical qubit
maximally entangled with the reference `7`; the ancilla block `3, 4, 5` is in the logical `|0⟩`
(transversal `|+⟩`) and the measurement ancilla `6` in `|+⟩`. -/
def ecFrame0 : StabFrame (Fin 8) (Fin 8) (Fin 0) :=
  ⟨![X 0 * X 1, X 1 * X 2, Z 0 * Z 1 * Z 2 * X 7, X 0 * Z 7, X 3, X 4, X 5, X 6], ![], ![]⟩

theorem isValid_ecFrame0 : ecFrame0.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  exact linearIndependent_of_dual _ ![Z 0 * X 7, Z 2, Z 7, X 7, Z 3, Z 4, Z 5, Z 6] (by decide)

/-- After the non-destructive measurement of `X̄ ⊗ X̄` with outcome `(-1)^m`. -/
def ecFrame1 (m : F2) : StabFrame (Fin 8) (Fin 8) (Fin 0) :=
  (ecFrame0.map ecLayer).measure (X 6) 4 m

/-- After the `X` measurement of the first data qubit with outcome `(-1)^{m'}` (the transversal
`X` measurement of the data block, which measures `Z̄ = X₀`). -/
def ecFrame2 (m m' : F2) : StabFrame (Fin 8) (Fin 8) (Fin 0) :=
  (ecFrame1 m).measure (X 0) 7 m'

/-- After the update of the Pauli frame by `Z̄^m X̄^{m'}` on the ancilla block. -/
def ecFrame (m m' : F2) : StabFrame (Fin 8) (Fin 8) (Fin 0) :=
  (ecFrame2 m m').map (inner (ifOne m (X 3) * ifOne m' (Z 3 * Z 4 * Z 5)))

theorem isValid_ecFrame1 (m : F2) : (ecFrame1 m).IsValid :=
  (isValid_ecFrame0.map _).measure (by decide) (by decide) m

theorem isValid_ecFrame2 (m m' : F2) : (ecFrame2 m m').IsValid := by
  refine (isValid_ecFrame1 m).measure (by decide) ?_ m'
  revert m
  decide

theorem isValid_ecFrame (m m' : F2) : (ecFrame m m').IsValid :=
  (isValid_ecFrame2 m m').map _

/-- **`X̄ ⊗ X̄` on two blocks** (Gottesman, Section 15.7.2, p. 302: "We can similarly measure
tensor products of logical `X` on multiple blocks"): after the measurement with outcome `(-1)^m`
the stabilizer contains `(-1)^m X̄ ⊗ X̄`, and the stabilizers of both codes are kept. -/
theorem ecFrame1_logical (m : F2) :
    (ecFrame1 m).gen 4 * (ecFrame1 m).gen 7 =
        Pauli.signed m (Z 0 * Z 1 * Z 2 * Z 3 * Z 4 * Z 5) ∧
      (ecFrame1 m).gen 0 = X 0 * X 1 ∧ (ecFrame1 m).gen 1 = X 1 * X 2 ∧
      (ecFrame1 m).gen 5 = X 3 * X 4 ∧ (ecFrame1 m).gen 6 = X 3 * X 5 := by
  revert m
  decide

theorem ecFrame2_eq (m m' : F2) :
    (ecFrame2 m m').gen = ![X 0 * X 1, X 1 * X 2, Z 3 * Z 4 * Z 5 * X 6 * X 7, X 0 * X 3 * Z 7,
      Pauli.signed m (X 6), X 3 * X 4, X 3 * X 5, Pauli.signed m' (X 0)] := by
  revert m m'
  decide

/-- **One-bit teleportation with the four Pauli outcomes** (Gottesman, Section 15.7.2, p. 302:
"The four possible results correspond to the original logical state with one of the four Paulis
`I, X, Y, Z` on it"). After the two measurements the ancilla block (qubits `3, 4, 5`) carries
the phase code (`X₃X₄`, `X₃X₅`), entangled with the reference by `(-1)^m X̄ X_R` and
`(-1)^{m'} Z̄ Z_R`: it holds the input logical qubit with the logical Pauli `Z̄^m X̄^{m'}`
(anticommuting with `X̄` when `m = 1` and with `Z̄` when `m' = 1`). -/
theorem ecFrame2_logical (m m' : F2) :
    (ecFrame2 m m').gen 2 * (ecFrame2 m m').gen 4 = Pauli.signed m (Z 3 * Z 4 * Z 5 * X 7) ∧
      (ecFrame2 m m').gen 3 * (ecFrame2 m m').gen 7 = Pauli.signed m' (X 3 * Z 7) ∧
      (ecFrame2 m m').gen 5 = X 3 * X 4 ∧ (ecFrame2 m m').gen 6 = X 3 * X 5 := by
  revert m m'
  decide

/-- The other qubits of the transversal `X` measurement of the data block give the same outcome
as the first: `(-1)^{m'} X₁` and `(-1)^{m'} X₂` are in the stabilizer. Their parities with the
first outcome are the syndrome of the phase code. -/
theorem ecFrame2_repeat (m m' : F2) :
    (ecFrame2 m m').gen 0 * (ecFrame2 m m').gen 7 = Pauli.signed m' (X 1) ∧
      (ecFrame2 m m').gen 1 * (ecFrame2 m m').gen 0 * (ecFrame2 m m').gen 7 =
        Pauli.signed m' (X 2) := by
  revert m m'
  decide

/-- **Phase-code error correction teleports the logical qubit** (Gottesman, Section 15.7.2,
p. 302). After the update of the Pauli frame by `Z̄^m X̄^{m'}` the stabilizer contains `X̄ X_R`
and `Z̄ Z_R` of the ancilla block and the reference, for all four outcomes: the logical qubit has
moved, unchanged, from the data block to the ancilla block. -/
theorem ecFrame_logical (m m' : F2) :
    (ecFrame m m').gen 2 * (ecFrame m m').gen 4 = Z 3 * Z 4 * Z 5 * X 7 ∧
      (ecFrame m m').gen 3 * (ecFrame m m').gen 7 = X 3 * Z 7 ∧
      (ecFrame m m').gen 5 = X 3 * X 4 ∧ (ecFrame m m').gen 6 = X 3 * X 5 := by
  revert m m'
  decide

end EC

/-! ### The logical CNOT -/

section CNOT

/-- Two blocks of the phase code: `A` on the qubits `0, 1, 2`, `B` on `3, 4, 5`. -/
def cnotCodeFrame : StabFrame (Fin 6) (Fin 4) (Fin 2) :=
  ⟨![X 0 * X 1, X 1 * X 2, X 3 * X 4, X 4 * X 5], ![Z 0 * Z 1 * Z 2, Z 3 * Z 4 * Z 5],
    ![X 0, X 3]⟩

theorem isValid_cnotCodeFrame : cnotCodeFrame.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  exact linearIndependent_of_dual _ ![Z 0, Z 2, Z 3, Z 5] (by decide)

/-- The transversal `CNOT` in the opposite direction: control in block `B`, target in block `A`.
-/
def revCnot : PauliAut (Fin 6) :=
  cnot 3 0 (by decide) * cnot 4 1 (by decide) * cnot 5 2 (by decide)

/-- **The logical `CNOT` of the phase code** (Gottesman, Section 15.7.2, p. 302: "A logical CNOT
can be performed by a transversal CNOT in the opposite direction"). The transversal `CNOT` from
`B` to `A` maps the stabilizer generators to products of generators and the logical operators as
the `CNOT` from `A` to `B` does: `X̄_A ↦ X̄_A X̄_B`, `X̄_B ↦ X̄_B`, `Z̄_A ↦ Z̄_A`,
`Z̄_B ↦ Z̄_A Z̄_B`. -/
theorem revCnotFrame_eq :
    (cnotCodeFrame.map revCnot).gen = ![X 0 * X 1, X 1 * X 2, X 0 * X 1 * (X 3 * X 4),
        X 1 * X 2 * (X 4 * X 5)] ∧
      (cnotCodeFrame.map revCnot).logX =
        ![Z 0 * Z 1 * Z 2 * (Z 3 * Z 4 * Z 5), Z 3 * Z 4 * Z 5] ∧
      (cnotCodeFrame.map revCnot).logZ = ![X 0, X 0 * X 3] := by
  decide

/-- The transversal `CNOT` also maps phase errors to phase errors, and so preserves the bias,
provided the physical `CNOT` does: by `BiasedNoise.exists_not_isDiag_midGateError_cnot` this
needs more than a qubit (Gottesman, Section 15.7.1). -/
theorem revCnot_ofZ (v : Fin 6 → F2) :
    revCnot (ofZ v) = ofZ ![v 0, v 1, v 2, v 3 + v 0, v 4 + v 1, v 5 + v 2] := by
  simp only [revCnot, PauliAut.mul_apply, cnot_ofZ]
  congr 1
  funext i
  fin_cases i <;> simp

end CNOT

end PhaseCodeGadgets
