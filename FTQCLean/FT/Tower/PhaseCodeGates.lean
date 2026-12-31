/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.FinTwo
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.FT.HierarchyTeleportation
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# The universal gates of the phase-code protocol, and bias preservation

Gottesman's Section 15.7.2 builds a universal fault-tolerant protocol for dominant phase errors
from the phase-error-correcting code: the gadgets for preparations and measurements in the `X` and
`Z` bases, `CNOT` and error correction are CSS gadgets (formalized, with their threshold, in
`FTQCLean.FT.Tower.PhaseCode*` and `FTQCLean.FT.Tower.PhaseCodeBorn`); the remaining gates come
from magic states, "the magic states for the `R_{π/4}` and `R_{π/8}` gates are `|0⟩ + i|1⟩` and
`|0⟩ + e^{iπ/4}|1⟩`", consumed by compressed gate teleportation, and the Clifford group is
completed by `Q` (`Y ↔ Z`) through Figure 15.10. Section 15.7.1 explains why the gates must be
bias-preserving and why a qubit `CNOT` is not. This file proves the exact Hilbert-space content
of these statements on a few qubits: amplitudes indexed by `Fin 2` (blocks of the phase code by
`Fin 2 × Fin 2 × Fin 2`), matrices `Matrix (Fin 2) (Fin 2) ℂ`, and Kronecker products on
`Fin 2 × Fin 2` for two-qubit operators.

## The gates

* `PhaseCodeGates.qU` (`√2 Q = Y + Z`): `Q` exchanges `Y` and `Z` and negates `X`
  (`qU_mul_pY`, `qU_mul_pZ`, `qU_mul_pX`); with `S = diag(1, i)` it gives the Hadamard gate,
  `√2 H = Z S (√2 Q) S` (`hU_eq`), and `S† = Z S` (`sM_conj`): with the Pauli frame, `Q` and
  `R_{π/4}` complete the Clifford gates `H`, `S`, `S†` of `STower`.

## The gadgets

* **Figure 15.10** (`fig1510`, `fig1510_corrected`, `fig1510_normSq`): `|ψ⟩` and `|0⟩ + i|1⟩`, a
  `CNOT` from `|ψ⟩` into the ancilla, the `X` measurement of `|ψ⟩` with outcome `m`: the ancilla
  holds `Y^{1-m} Q |ψ⟩`, both outcomes have probability `1/2`, and the frame correction `Y^{1-m}`
  restores `Q |ψ⟩`.
* **`R_{π/4}` and `R_{π/8}`** (Figure 13.7 on one qubit, `rGadget`, `rGadget_corrected`; the
  `n`-qubit form is `compressed_teleportation` of `FTQCLean.FT.HierarchyTeleportation`): the
  ancilla `|0⟩ + e^{iθ}|1⟩`, a `CNOT` from it into `|ψ⟩`, the `Z` measurement of `|ψ⟩`: the
  ancilla holds `D X^m |ψ⟩`, `D = diag(1, e^{iθ})`, and `D X^m D†` restores `D |ψ⟩`. The
  correction is the Pauli `Y` for `R_{π/4}` (`dM_pi_div_two_conj`) and the Clifford
  `e^{-iπ/4} S X` for `R_{π/8}` (`dM_pi_div_four_conj`).

## The gadgets under phase faults

* **`Q`** (`fig1510_faults`): phase faults anywhere in Figure 15.10 (on both inputs, on both
  outputs of the `CNOT`) leave `P Q |ψ⟩` after the frame correction, with the Pauli operator
  `P = Y^{1-m} Z^{b+d} Y^{1-(m+a+b+c)}`. A phase fault is a Pauli fault of the logical `Q`
  location, but not always a phase fault: `Q` maps `Z` to `Y`.
* **`R_{π/4}`, `R_{π/8}`** (`rGadget_faults`): phase faults anywhere in the gadget leave
  `± Z^{a+b+d} D |ψ⟩`: **the `R` gadgets are bias-preserving**. A flipped record (an `X` fault
  before the measurement) leaves `(D X D†) D |ψ⟩` (`rGadget_flip`): a `Y` error for `R_{π/4}`, the
  non-Pauli error `e^{-iπ/4} S X` for `R_{π/8}` (`sM_mul_pX_ne_smul_pauli`).
* **Figure 15.10 on the phase code** (`encQ_ideal`, `encQ_faults`, `encQ_single_fault`,
  `encQ_branch_ne_zero`): with `|ψ⟩` and `|0⟩ + i|1⟩` encoded in the three-qubit phase code, the
  logical `CNOT` (transversal) and the logical `X` measurement (transversal, decoded by majority)
  of `PFT`, every branch with an outcome word that is not a codeword vanishes, and the gadget
  **tolerates one phase fault**: with at most one phase fault anywhere (on either block, before
  or after the `CNOT`), the majority of the outcomes is the logical outcome and the output block
  is the encoding of `Y^{1 - maj m} Q |ψ⟩` with at most one phase error. The encoded ancilla is
  assumed ideal (it comes from distillation).
* **Injection into the phase code** (`encode_faults`, `encode_faults_zero`,
  `encode_yAnc_fault_orthogonal`): the encoder of the phase code (`PhaseTower.prepOpL false`,
  `CNOT`s from two `|+⟩` qubits into the injected qubit) maps `|φ⟩` to `φ(x₀ + x₁ + x₂)`; a phase
  fault on a `|+⟩` qubit is a single correctable phase error, a phase fault on the injected qubit
  is the logical `Z̄` on `|φ⟩`. It is harmless for `|0⟩` (the gadget `|0̄⟩` of `PFT` is phase
  fault tolerant) and a logical error for `|0⟩ + i|1⟩` (the injected `|Ȳ⟩` must be distilled).

* **Distillation of `|0⟩ + i|1⟩`** (`hwt_mod_four`, `transversalS_phase`): the words of the
  Hamming code have weight `0` or `4` (even) and `3` or `7` (odd), so transversal `S` multiplies
  `|0̄⟩` by `1` and `|1̄⟩` by `-i`: "the transversal `R_{π/4}` does a logical `R_{-π/4}`".

## Bias preservation (Section 15.7.1)

* `hamiltonian_eq`, `evol`, `evol_add`, `evol_pi_div_two`: the Hamiltonian
  `ℋ = ½(I + Z) ⊗ I + ½(I - Z) ⊗ X` is `CNOT`, and `e^{-iθℋ} = cos θ - i sin θ ℋ` is a
  one-parameter group reaching `-i CNOT` at `θ = π/2`.
* **Eqs. (15.12)-(15.13)** (`eq_15_13`, `errMid_eq`, `errMid_not_isDiag`, `faulty_cnot`): a phase
  fault on the target at `θ = π/4` leaves the error `|0⟩⟨0| ⊗ Z - |1⟩⟨1| ⊗ Y`, which is not a phase
  error.
* `effErr_of_commute`: if every `U t` of an implementation commutes with the fault, the fault is
  left unchanged whatever its time ("When the Hamiltonian commutes with the error, it doesn't
  matter when the error occurs relative to the gate"); `cz_biasPreserving`: the diagonal
  implementation of controlled-`Z` is bias-preserving.
* **`no_biasPreserving_cnot`** ("For qubits, this is an unavoidable problem with CNOT gates"):
  along *every* continuous path of two-qubit unitaries from `I` to `CNOT`, some time leaves a
  non-diagonal effective error for a phase fault on the target. The book discusses
  bias-preserving `CNOT`s only in continuous-variable systems (the path leaves the qubit
  subspace); it gives no model of one, and none is formalized. The noise model of
  `PhaseTower.phaseReduction` (phase faults at rate `p_Z`, others at `p_X`, at every location,
  `CNOT`s included) is the bias-preserving-`CNOT` model at the level of fault rates.

## Book errata

* Eq. (15.13) as printed reads `½ [I ⊗ Z - 2 (I - Z) ⊗ Y + Z ⊗ Z] CNOT`; the coefficient of
  `(I - Z) ⊗ Y` is `1` (`eq_15_13`), as unitarity requires (with `2` the error on `|1⟩` of the
  control would be `-2Y`).
* `e^{-iπ/2 ℋ} = -i CNOT`, not `i CNOT` (a global phase).

## Restrictions

* Identities on at most two blocks of the phase code, with phase faults (and, for the `R`
  gadgets, a flipped record); the gadgets are not composed with the threshold theorem.
  Composing them needs encoded magic states on the phase code (from distillation) and a level
  reduction for circuits with non-stabilizer inputs; see
  `FTQCLean.FT.Tower.PhaseCodeBorn` for the Born-rule threshold of the CSS part.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.1 (eqs. (15.12)-(15.13), pp. 300-301), Section 15.7.2 (Figure 15.10, p. 304),
Section 13.3 (Figures 13.6, 13.7).
-/

open Complex Matrix

namespace PhaseCodeGates

/-! ### Single-qubit gates -/

section Single

/-- `√2 Q = Y + Z`, Gottesman's gate `Q` (the single-qubit Clifford gate exchanging `Y` and `Z`)
without its normalization. -/
def qU : Matrix (Fin 2) (Fin 2) ℂ := !![1, -I; I, -1]

/-- `√2 H`, the Hadamard gate without its normalization. -/
def hU : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- The diagonal gate `diag(1, e^{iθ})`: `S` for `θ = π/2`, `T` (`R_{π/8}` up to a global phase)
for `θ = π/4`. -/
noncomputable def dM (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, exp (θ * I)]

/-- Powers of a Pauli matrix indexed by a bit. -/
def ppow (P : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then 1 else P

/-- `Q Y = Z Q`: `Q` maps `Y` to `Z`. -/
theorem qU_mul_pY : qU * FinTwo.pauliY = FinTwo.pauliZ * qU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qU, FinTwo.pauliY_eq,
    FinTwo.pauliZ_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Q Z = Y Q`: `Q` maps `Z` to `Y`. -/
theorem qU_mul_pZ : qU * FinTwo.pauliZ = FinTwo.pauliY * qU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qU, FinTwo.pauliY_eq,
    FinTwo.pauliZ_eq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Q X = -X Q`: `Q` maps `X` to `-X`. -/
theorem qU_mul_pX : qU * FinTwo.pauliX = -(FinTwo.pauliX * qU) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qU, FinTwo.pauliX_eq, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem pY_mul_self : FinTwo.pauliY * FinTwo.pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [FinTwo.pauliY_eq, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem pX_mul_self : FinTwo.pauliX * FinTwo.pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [FinTwo.pauliX_eq, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- **The Hadamard gate from `Q` and `S`**: `√2 H = Z S (√2 Q) S`. With the Pauli frame, the gates
`Q` and `R_{π/4}` generate the single-qubit Clifford gates of `STower` (Gottesman, p. 304: `Q`
completes the Clifford group). -/
theorem hU_eq : hU = FinTwo.pauliZ * (Matrix.diagPhase Complex.I) * qU
    * (Matrix.diagPhase Complex.I) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hU, FinTwo.pauliZ_eq, Matrix.diagPhase, qU,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- `S† = Z S`. -/
theorem sM_conj : (Matrix.diagPhase Complex.I)ᴴ = FinTwo.pauliZ * (Matrix.diagPhase Complex.I) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagPhase, FinTwo.pauliZ_eq,
    Matrix.mul_apply, Fin.sum_univ_two]

/-- `S = diag(1, e^{iπ/2})`. -/
theorem dM_pi_div_two : dM (Real.pi / 2) = Matrix.diagPhase Complex.I := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dM, Matrix.diagPhase]

/-- `diag(1, e^{iθ})` is unitary. -/
theorem dM_conj_mul (θ : ℝ) : (dM θ)ᴴ * dM θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dM, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

theorem ppow_mul_self {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = 1) (k : Fin 2) :
    ppow P k * ppow P k = 1 := by
  fin_cases k <;> simp [ppow, hP]

/-- The correction of the `R_{π/4}` gadget is the Pauli `Y`: `S X S† = Y`. -/
theorem dM_pi_div_two_conj : dM (Real.pi / 2) * FinTwo.pauliX * (dM (Real.pi / 2))ᴴ
    = FinTwo.pauliY := by
  rw [dM_pi_div_two]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagPhase, FinTwo.pauliX_eq, FinTwo.pauliY_eq, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The correction of the `R_{π/8}` gadget is the Clifford gate `e^{-iπ/4} S X`, not a Pauli:
`T X T† = e^{-iπ/4} S X`. -/
theorem dM_pi_div_four_conj :
    dM (Real.pi / 4) * FinTwo.pauliX * (dM (Real.pi / 4))ᴴ = exp (-
      (Real.pi / 4 : ℝ) * I) • ((Matrix.diagPhase Complex.I) * FinTwo.pauliX) := by
  have hc : (starRingEnd ℂ) (exp (Real.pi / 4 * I)) = exp (-(Real.pi / 4 * I)) := by
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have h : exp (Real.pi / 4 * I) = exp (-(Real.pi / 4 * I)) * exp (Real.pi / 2 * I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.exp_pi_div_two_mul_I] at h
  ext i j; fin_cases i <;> fin_cases j
  · simp [dM, Matrix.diagPhase, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [dM, Matrix.diagPhase, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two, hc]
  · simpa [dM, Matrix.diagPhase, FinTwo.pauliX_eq, Matrix.mul_apply,
      Fin.sum_univ_two] using h
  · simp [dM, Matrix.diagPhase, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two]

end Single

/-! ### Two-qubit gadgets on amplitudes -/

section Gadget

/-- A state of two qubits: the amplitude of `|a b⟩`. -/
abbrev V2 : Type := Fin 2 → Fin 2 → ℂ

/-- The product state `|ψ⟩ ⊗ |φ⟩`. -/
def prod2 (ψ φ : Fin 2 → ℂ) : V2 := fun a b => ψ a * φ b

/-- `CNOT` with the first qubit as control: `|a b⟩ ↦ |a, b + a⟩`. -/
def cnot12 (v : V2) : V2 := fun a b => v a (b + a)

/-- `CNOT` with the second qubit as control: `|a b⟩ ↦ |a + b, b⟩`. -/
def cnot21 (v : V2) : V2 := fun a b => v (a + b) b

/-- The phase fault `Z^e` on the first qubit. -/
def zOn1 (e : Fin 2) (v : V2) : V2 := fun a b => (-1) ^ (e.val * a.val) * v a b

/-- The phase fault `Z^e` on the second qubit. -/
def zOn2 (e : Fin 2) (v : V2) : V2 := fun a b => (-1) ^ (e.val * b.val) * v a b

/-- **The `X` measurement of the first qubit** with outcome `m`: the (unnormalized) projection
`⟨0| + (-1)^m ⟨1|` of the first qubit, leaving the state of the second. -/
def xMeas1 (m : Fin 2) (v : V2) : Fin 2 → ℂ := fun b => v 0 b + (-1) ^ m.val * v 1 b

/-- **The `Z` measurement of the first qubit** with outcome `m`: the projection `⟨m|`. -/
def zMeas1 (m : Fin 2) (v : V2) : Fin 2 → ℂ := fun b => v m b

/-- **The ancilla `|0⟩ + i|1⟩`** of the `Q` and `R_{π/4}` gadgets (unnormalized). -/
def yAnc : Fin 2 → ℂ := ![1, I]

/-- **The magic ancilla `|0⟩ + e^{iθ}|1⟩ = diag(1, e^{iθ}) (|0⟩ + |1⟩)`** (unnormalized):
`|0⟩ + i|1⟩` for `θ = π/2`, `|0⟩ + e^{iπ/4}|1⟩` for `θ = π/4`. -/
noncomputable def dAnc (θ : ℝ) : Fin 2 → ℂ := ![1, exp (θ * I)]

/-! #### Moving phase faults through the gadgets -/

theorem neg_one_pow_fin_add (e a b : Fin 2) :
    ((-1 : ℂ) ^ (e.val * (a + b).val)) = (-1) ^ (e.val * a.val) * (-1) ^ (e.val * b.val) := by
  fin_cases e <;> fin_cases a <;> fin_cases b <;> simp

theorem ppow_pZ_mulVec (e : Fin 2) (ψ : Fin 2 → ℂ) (a : Fin 2) :
    (ppow FinTwo.pauliZ e *ᵥ ψ) a = (-1) ^ (e.val * a.val) * ψ a := by
  fin_cases e <;> fin_cases a <;>
    simp [ppow, FinTwo.pauliZ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply]

theorem prod2_zLeft (e : Fin 2) (ψ φ : Fin 2 → ℂ) :
    prod2 (ppow FinTwo.pauliZ e *ᵥ ψ) φ = zOn1 e (prod2 ψ φ) := by
  funext a b; simp only [prod2, zOn1, ppow_pZ_mulVec]; ring

theorem prod2_zRight (e : Fin 2) (ψ φ : Fin 2 → ℂ) :
    prod2 ψ (ppow FinTwo.pauliZ e *ᵥ φ) = zOn2 e (prod2 ψ φ) := by
  funext a b; simp only [prod2, zOn2, ppow_pZ_mulVec]; ring

theorem neg_one_pow_add_fin (e f a : Fin 2) :
    ((-1 : ℂ) ^ ((e + f).val * a.val)) = (-1) ^ (e.val * a.val) * (-1) ^ (f.val * a.val) := by
  fin_cases e <;> fin_cases f <;> fin_cases a <;> simp

/-- A phase fault on the control commutes with the `CNOT`. -/
theorem cnot12_zOn1 (e : Fin 2) (v : V2) : cnot12 (zOn1 e v) = zOn1 e (cnot12 v) := rfl

/-- A phase fault on the target before the `CNOT` is a phase fault on both qubits after it. -/
theorem cnot12_zOn2 (e : Fin 2) (v : V2) : cnot12 (zOn2 e v) = zOn1 e (zOn2 e (cnot12 v)) := by
  funext a b; simp only [cnot12, zOn1, zOn2, add_comm b a, neg_one_pow_fin_add]; ring

/-- A phase fault on the control commutes with the `CNOT`. -/
theorem cnot21_zOn2 (e : Fin 2) (v : V2) : cnot21 (zOn2 e v) = zOn2 e (cnot21 v) := rfl

/-- A phase fault on the target before the `CNOT` is a phase fault on both qubits after it. -/
theorem cnot21_zOn1 (e : Fin 2) (v : V2) : cnot21 (zOn1 e v) = zOn1 e (zOn2 e (cnot21 v)) := by
  funext a b; simp only [cnot21, zOn1, zOn2, neg_one_pow_fin_add]; ring

/-- A phase fault before an `X` measurement flips its outcome. -/
theorem xMeas1_zOn1 (m e : Fin 2) (v : V2) : xMeas1 m (zOn1 e v) = xMeas1 (m + e) v := by
  funext b; fin_cases m <;> fin_cases e <;> simp [xMeas1, zOn1]

/-- A phase fault on the other qubit is left on it. -/
theorem xMeas1_zOn2 (m e : Fin 2) (v : V2) : xMeas1 m (zOn2 e v)
    = ppow FinTwo.pauliZ e *ᵥ xMeas1 m v := by
  funext b; simp only [xMeas1, zOn2, ppow_pZ_mulVec]; ring

/-- A phase fault before a `Z` measurement changes only the sign. -/
theorem zMeas1_zOn1 (m e : Fin 2) (v : V2) :
    zMeas1 m (zOn1 e v) = (-1 : ℂ) ^ (e.val * m.val) • zMeas1 m v := by
  funext b; simp [zMeas1, zOn1]

theorem zMeas1_zOn2 (m e : Fin 2) (v : V2) : zMeas1 m (zOn2 e v)
    = ppow FinTwo.pauliZ e *ᵥ zMeas1 m v := by
  funext b; simp only [zMeas1, zOn2, ppow_pZ_mulVec]

/-! #### Figure 15.10: the `Q` gadget -/

/-- **Figure 15.10, the compressed teleportation of `Q`** (Gottesman, p. 304): `|ψ⟩` and the
ancilla `|0⟩ + i|1⟩`, a `CNOT` from `|ψ⟩` into the ancilla, and the `X` measurement of `|ψ⟩` with
outcome `m` leave the ancilla in `Y^{1-m} (√2 Q) |ψ⟩`. -/
theorem fig1510 (ψ : Fin 2 → ℂ) (m : Fin 2) :
    xMeas1 m (cnot12 (prod2 ψ yAnc)) = (ppow FinTwo.pauliY (1 - m) * qU) *ᵥ ψ := by
  funext b
  fin_cases m <;> fin_cases b <;>
    simp [xMeas1, cnot12, prod2, yAnc, ppow, FinTwo.pauliY_eq, qU, Matrix.mulVec,
      dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply] <;> ring_nf

/-- **The `Q` gadget is correct**: after the Pauli correction `Y^{1-m}` (absorbed into the Pauli
frame) the ancilla holds `√2 Q |ψ⟩`, whatever the outcome. -/
theorem fig1510_corrected (ψ : Fin 2 → ℂ) (m : Fin 2) :
    ppow FinTwo.pauliY (1 - m) *ᵥ xMeas1 m (cnot12 (prod2 ψ yAnc)) = qU *ᵥ ψ := by
  rw [fig1510, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ppow_mul_self pY_mul_self,
    Matrix.one_mul]

/-- **Both outcomes of the `Q` gadget are equally likely**: the squared norm of the unnormalized
branch is `2 ‖ψ‖²` for each outcome; with the normalizations `1 / √2` of the ancilla and of the
projection, each outcome has probability `‖ψ‖² / 2`. -/
theorem fig1510_normSq (ψ : Fin 2 → ℂ) (m : Fin 2) :
    ∑ b, Complex.normSq (xMeas1 m (cnot12 (prod2 ψ yAnc)) b) = 2 * ∑ b, Complex.normSq (ψ b) := by
  fin_cases m <;>
    simp [xMeas1, cnot12, prod2, yAnc, Fin.sum_univ_two, Complex.normSq_apply] <;> ring

/-- **Phase faults in the `Q` gadget are Pauli errors on its output.** Let the gadget suffer
phase faults `Z^a` on `|ψ⟩` and `Z^b` on the ancilla before the `CNOT`, and `Z^c`, `Z^d` on the
two qubits after it. With the recorded outcome `m` and its correction `Y^{1-m}`, the output is
`P (√2 Q) |ψ⟩` for the Pauli operator `P = Y^{1-m} Z^{b+d} Y^{1-(m+a+b+c)}`: a phase fault
anywhere in the gadget is a Pauli fault of the logical `Q` location (an `X`, `Y` or `Z`; the
gadget does not preserve the bias, as `Q` itself maps `Z` to `Y`). -/
theorem fig1510_faults (ψ : Fin 2 → ℂ) (a b c d m : Fin 2) :
    ppow FinTwo.pauliY (1 - m) *ᵥ xMeas1 m (zOn1 c (zOn2 d (cnot12
        (prod2 (ppow FinTwo.pauliZ a *ᵥ ψ) (ppow FinTwo.pauliZ b *ᵥ yAnc))))) =
      (ppow FinTwo.pauliY (1 - m) * ppow FinTwo.pauliZ (b + d) * ppow FinTwo.pauliY (1 - (m + a + b
        + c))) *ᵥ (qU *ᵥ ψ) := by
  have hv : zOn1 c (zOn2 d (cnot12 (zOn1 a (zOn2 b (prod2 ψ yAnc))))) =
      zOn1 (a + b + c) (zOn2 (b + d) (cnot12 (prod2 ψ yAnc))) := by
    rw [cnot12_zOn1, cnot12_zOn2]
    funext x y
    simp only [zOn1, zOn2, neg_one_pow_add_fin]
    ring
  rw [prod2_zLeft, prod2_zRight, hv, xMeas1_zOn1, xMeas1_zOn2, fig1510]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, add_assoc]

/-! #### The `R_{π/4}` and `R_{π/8}` gadgets (Figure 13.7 on one qubit) -/

/-- **The compressed teleportation of a diagonal gate** (Gottesman, Section 13.3.2, Figure 13.7,
for one qubit; `HierarchyTeleportation.compressed_teleportation` on `n` qubits): `|ψ⟩` and the
magic ancilla `|0⟩ + e^{iθ}|1⟩`, a `CNOT` from the ancilla into `|ψ⟩`, and the `Z` measurement of
`|ψ⟩` with outcome `m` leave the ancilla in `D X^m |ψ⟩`, `D = diag(1, e^{iθ})`. -/
theorem rGadget (θ : ℝ) (ψ : Fin 2 → ℂ) (m : Fin 2) :
    zMeas1 m (cnot21 (prod2 ψ (dAnc θ))) = (dM θ * ppow FinTwo.pauliX m) *ᵥ ψ := by
  funext b
  fin_cases m <;> fin_cases b <;>
    simp [zMeas1, cnot21, prod2, dAnc, dM, ppow, FinTwo.pauliX_eq, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply] <;> ring

/-- **The `R` gadget is correct**: the correction `D X^m D†` restores `D |ψ⟩`. -/
theorem rGadget_corrected (θ : ℝ) (ψ : Fin 2 → ℂ) (m : Fin 2) :
    (dM θ * ppow FinTwo.pauliX m * (dM θ)ᴴ) *ᵥ zMeas1 m (cnot21 (prod2 ψ (dAnc θ))) = dM θ *ᵥ ψ :=
      by
  rw [rGadget, Matrix.mulVec_mulVec]
  congr 1
  calc dM θ * ppow FinTwo.pauliX m * (dM θ)ᴴ * (dM θ * ppow FinTwo.pauliX m)
      = dM θ * (ppow FinTwo.pauliX m * ((dM θ)ᴴ * dM θ) * ppow FinTwo.pauliX m) := by
        simp only [Matrix.mul_assoc]
    _ = dM θ := by rw [dM_conj_mul, Matrix.mul_one, ppow_mul_self pX_mul_self, Matrix.mul_one]

/-- The correction of the `R` gadget commutes with a phase error up to the sign `(-1)^{k m}`. -/
theorem rCorr_mul_ppow_pZ (θ : ℝ) (m k : Fin 2) :
    dM θ * ppow FinTwo.pauliX m * (dM θ)ᴴ * ppow FinTwo.pauliZ k =
      ((-1 : ℂ) ^ (k.val * m.val)) • (ppow FinTwo.pauliZ k * (dM θ * ppow FinTwo.pauliX m
        * (dM θ)ᴴ)) := by
  ext i j
  fin_cases m <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.conjTranspose_apply] <;>
    simp [dM, ppow, FinTwo.pauliX_eq, FinTwo.pauliZ_eq, Matrix.one_apply]

/-- **The `R` gadgets preserve the bias.** Let the gadget suffer phase faults `Z^a` on `|ψ⟩` and
`Z^b` on the magic ancilla before the `CNOT`, and `Z^c`, `Z^d` on the two qubits after it. With the
recorded outcome `m` (a phase fault does not flip a `Z` measurement) and its correction
`D X^m D†`, the output is `± Z^{a+b+d} D |ψ⟩`: every phase fault of the `R_{π/4}` and `R_{π/8}`
gadgets is a phase error of the output. -/
theorem rGadget_faults (θ : ℝ) (ψ : Fin 2 → ℂ) (a b c d m : Fin 2) :
    (dM θ * ppow FinTwo.pauliX m * (dM θ)ᴴ) *ᵥ zMeas1 m (zOn1 c (zOn2 d (cnot21
        (prod2 (ppow FinTwo.pauliZ a *ᵥ ψ) (ppow FinTwo.pauliZ b *ᵥ dAnc θ))))) =
      ((-1 : ℂ) ^ ((a + c).val * m.val) * (-1) ^ ((a + b + d).val * m.val)) •
        (ppow FinTwo.pauliZ (a + b + d) *ᵥ (dM θ *ᵥ ψ)) := by
  have hv : zOn1 c (zOn2 d (cnot21 (zOn1 a (zOn2 b (prod2 ψ (dAnc θ)))))) =
      zOn1 (a + c) (zOn2 (a + b + d) (cnot21 (prod2 ψ (dAnc θ)))) := by
    rw [cnot21_zOn1, cnot21_zOn2]
    funext x y
    simp only [zOn1, zOn2, neg_one_pow_add_fin]
    ring
  rw [prod2_zLeft, prod2_zRight, hv, zMeas1_zOn1, zMeas1_zOn2, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, rCorr_mul_ppow_pZ, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec,
    rGadget_corrected]

/-- **A flipped record in the `R` gadget** (an `X` fault before the `Z` measurement, or a record
fault): the correction of the wrong outcome leaves `(D X D†) D |ψ⟩`. For `R_{π/4}` this is the
Pauli error `Y` (`dM_pi_div_two_conj`); for `R_{π/8}` it is the Clifford error `e^{-iπ/4} S X`
(`dM_pi_div_four_conj`), which is not a Pauli error (`sM_mul_pX_ne_smul_pauli`). -/
theorem rGadget_flip (θ : ℝ) (ψ : Fin 2 → ℂ) (m : Fin 2) :
    (dM θ * ppow FinTwo.pauliX (m + 1) * (dM θ)ᴴ) *ᵥ zMeas1 m (cnot21 (prod2 ψ (dAnc θ))) =
      (dM θ * FinTwo.pauliX * (dM θ)ᴴ) *ᵥ (dM θ *ᵥ ψ) := by
  rw [rGadget, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  refine congrArg (· *ᵥ ψ) ?_
  have hX : ppow FinTwo.pauliX (m + 1) * ppow FinTwo.pauliX m = FinTwo.pauliX := by
    fin_cases m <;> simp [ppow]
  calc dM θ * ppow FinTwo.pauliX (m + 1) * (dM θ)ᴴ * (dM θ * ppow FinTwo.pauliX m)
      = dM θ * (ppow FinTwo.pauliX (m + 1) * ((dM θ)ᴴ * dM θ) * ppow FinTwo.pauliX m) := by
        simp only [Matrix.mul_assoc]
    _ = dM θ * FinTwo.pauliX * (dM θ)ᴴ * dM θ := by
        rw [dM_conj_mul, Matrix.mul_one, hX, Matrix.mul_assoc, dM_conj_mul, Matrix.mul_one]

/-- **`S X` is not a multiple of a Pauli matrix**, so the error of a flipped record in the
`R_{π/8}` gadget is not a Pauli error. -/
theorem sM_mul_pX_ne_smul_pauli (c : ℂ) :
    (Matrix.diagPhase Complex.I) * FinTwo.pauliX ≠ c • 1 ∧ (Matrix.diagPhase Complex.I)
      * FinTwo.pauliX ≠ c • FinTwo.pauliX ∧ (Matrix.diagPhase Complex.I) * FinTwo.pauliX ≠ c
      • FinTwo.pauliY ∧ (Matrix.diagPhase Complex.I) * FinTwo.pauliX ≠ c • FinTwo.pauliZ := by
  have e01 : ((Matrix.diagPhase Complex.I) * FinTwo.pauliX) 0 1 = 1 := by
      simp [Matrix.diagPhase, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : ((Matrix.diagPhase Complex.I) * FinTwo.pauliX) 1 0 = I := by
      simp [Matrix.diagPhase, FinTwo.pauliX_eq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrFun (congrFun h 0) 1
    rw [e01, Matrix.smul_apply] at h1
    simp at h1
  · have h1 : (1 : ℂ) = c := by
      have h' := congrFun (congrFun h 0) 1
      rw [e01, Matrix.smul_apply] at h'
      simpa [FinTwo.pauliX_eq] using h'
    have h2 : I = c := by
      have h' := congrFun (congrFun h 1) 0
      rw [e10, Matrix.smul_apply] at h'
      simpa [FinTwo.pauliX_eq] using h'
    simpa using congrArg Complex.re (h2.trans h1.symm)
  · have h2 : c * I = 1 * I := by
      have h' := congrFun (congrFun h 1) 0
      rw [e10, Matrix.smul_apply] at h'
      simpa [FinTwo.pauliY_eq] using h'.symm
    have h1 : (1 : ℂ) = c * -I := by
      have h' := congrFun (congrFun h 0) 1
      rw [e01, Matrix.smul_apply] at h'
      simpa [FinTwo.pauliY_eq] using h'
    rw [mul_right_cancel₀ Complex.I_ne_zero h2] at h1
    simp [Complex.ext_iff] at h1
  · have h1 := congrFun (congrFun h 0) 1
    rw [e01, Matrix.smul_apply] at h1
    simp [FinTwo.pauliZ_eq] at h1

end Gadget

/-! ### Bias preservation of two-qubit gates (Section 15.7.1) -/

section Bias

open scoped Kronecker

/-- The projection `|0⟩⟨0| = (I + Z) / 2`. -/
def p0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- The projection `|1⟩⟨1| = (I - Z) / 2`. -/
def p1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- **`CNOT`** (control the first qubit): `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ X`. -/
def cnotM : TwoQubitMat := p0 ⊗ₖ 1 + p1 ⊗ₖ FinTwo.pauliX

/-- A phase fault on the target, `I ⊗ Z`. -/
def z2 : TwoQubitMat := 1 ⊗ₖ FinTwo.pauliZ

/-- **Gottesman's Hamiltonian is `CNOT`**: `ℋ = ½ (I + Z) ⊗ I + ½ (I - Z) ⊗ X = CNOT`. -/
theorem hamiltonian_eq :
    (1 / 2 : ℂ) • ((1 + FinTwo.pauliZ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
      (1 / 2 : ℂ) • ((1 - FinTwo.pauliZ) ⊗ₖ FinTwo.pauliX) =
      cnotM := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotM, p0, p1, FinTwo.pauliZ_eq, FinTwo.pauliX_eq] <;> norm_num

theorem cnotM_mul_self : cnotM * cnotM = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotM, p0, p1, FinTwo.pauliX_eq, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two,
      Matrix.one_apply]

theorem cnotM_conjTranspose : cnotMᴴ = cnotM := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cnotM, p0, p1, FinTwo.pauliX_eq]

/-- **The evolution `e^{-iθℋ}` under the Hamiltonian `ℋ = CNOT`**: since `ℋ² = I`,
`e^{-iθℋ} = cos θ I - i sin θ ℋ`. -/
noncomputable def evol (θ : ℝ) : TwoQubitMat := (Real.cos θ : ℂ) • 1 - (I * Real.sin θ) • cnotM

/-- The evolution is a one-parameter group. -/
theorem evol_add (s t : ℝ) : evol s * evol t = evol (s + t) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [evol, cnotM, p0, p1, FinTwo.pauliX_eq, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two,
      Matrix.one_apply, Real.cos_add, Real.sin_add] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- **The evolution for the time `π/2` is `CNOT`**, up to the global phase `-i` (Gottesman writes
`i CNOT`; a global phase either way). -/
theorem evol_pi_div_two : evol (Real.pi / 2) = (-I) • cnotM := by
  simp [evol]

/-- The effective error of a phase fault on the target at the time `θ` of the evolution, as an
operator: `e^{-iθℋ} (I ⊗ Z) e^{iθℋ} = cos² θ (I ⊗ Z) + sin² θ (Z ⊗ Z) - cos θ sin θ (I - Z) ⊗ Y`. -/
theorem evol_conj_z2 (θ : ℝ) :
    evol θ * z2 * evol (-θ) = ((Real.cos θ ^ 2 : ℝ) : ℂ) • z2 + ((Real.sin θ ^ 2 : ℝ) : ℂ) •
      (FinTwo.pauliZ ⊗ₖ FinTwo.pauliZ) -
        ((Real.cos θ * Real.sin θ : ℝ) : ℂ) • ((1 - FinTwo.pauliZ) ⊗ₖ FinTwo.pauliY) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [evol, z2, cnotM, p0, p1, FinTwo.pauliX_eq, FinTwo.pauliY_eq,
      FinTwo.pauliZ_eq, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply] <;> ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- **Eqs. (15.12)-(15.13)**: a phase fault on the target halfway through the evolution of `CNOT`
gives `e^{-iπ/4 ℋ} (I ⊗ Z) e^{iπ/4 ℋ} CNOT = ½ [I ⊗ Z - (I - Z) ⊗ Y + Z ⊗ Z] CNOT`. (The book's
eq. (15.13) prints the coefficient `2` in front of `(I - Z) ⊗ Y`; the correct coefficient is `1`,
as the unitarity of the error requires: `errMid_eq`.) -/
theorem eq_15_13 :
    evol (Real.pi / 4) * z2 * evol (-(Real.pi / 4)) * cnotM =
      (1 / 2 : ℂ) • (z2 - (1 - FinTwo.pauliZ) ⊗ₖ FinTwo.pauliY + FinTwo.pauliZ ⊗ₖ FinTwo.pauliZ)
        * cnotM := by
  have hc : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcs : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, ← sq, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [evol_conj_z2, hc, hs, hcs]
  congr 1
  push_cast
  module

/-- **The error left by a mid-gate phase fault**: `½ [I ⊗ Z - (I - Z) ⊗ Y + Z ⊗ Z] =
|0⟩⟨0| ⊗ Z - |1⟩⟨1| ⊗ Y`, a phase error on the target if the control is `0` and a `Y` error if it
is `1` ("the second qubit could have either a `Y` or a `Z` error"). -/
theorem errMid_eq : (1 / 2 : ℂ) • (z2 - (1 - FinTwo.pauliZ) ⊗ₖ FinTwo.pauliY + FinTwo.pauliZ
    ⊗ₖ FinTwo.pauliZ) = p0 ⊗ₖ FinTwo.pauliZ - p1 ⊗ₖ FinTwo.pauliY := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [z2, p0, p1, FinTwo.pauliY_eq, FinTwo.pauliZ_eq] <;> ring

/-- The error left by a mid-gate phase fault is not diagonal: it is not a phase error. -/
theorem errMid_not_isDiag : ¬ Matrix.IsDiag (p0 ⊗ₖ FinTwo.pauliZ - p1 ⊗ₖ FinTwo.pauliY :
    TwoQubitMat) := by
  intro h
  have := h (show ((1 : Fin 2), (0 : Fin 2)) ≠ ((1 : Fin 2), (1 : Fin 2)) by decide)
  simp [p0, p1, FinTwo.pauliY_eq, FinTwo.pauliZ_eq] at this

/-- **The faulty `CNOT` itself**: with the phase fault at the time `π/4` of the evolution of time
`π/2`, the gate performed is `-i (|0⟩⟨0| ⊗ Z - |1⟩⟨1| ⊗ Y) CNOT`. -/
theorem faulty_cnot :
    evol (Real.pi / 4) * z2 * evol (Real.pi / 4) = (-I) • ((p0 ⊗ₖ FinTwo.pauliZ - p1
      ⊗ₖ FinTwo.pauliY) * cnotM) := by
  have e : evol (Real.pi / 4) * z2 * evol (Real.pi / 4) =
      evol (Real.pi / 4) * z2 * evol (-(Real.pi / 4)) * evol (Real.pi / 2) := by
    rw [Matrix.mul_assoc _ (evol _) (evol _), evol_add]
    congr 2
    ring
  rw [e, evol_pi_div_two, Matrix.mul_smul, eq_15_13, errMid_eq]

/-! #### Bias preservation along a path of unitaries -/

/-- **The effective error of a fault `P` at the time `t` of an implementation `U` of a gate**
(Gottesman, eq. (15.12)): the gate actually performed, `U T (U t)† P (U t)`, is
`E (U T)` with `E = U T (U t)† P (U t) (U T)†`. -/
def effErr {n : Type*} [Fintype n] (U : ℝ → Matrix n n ℂ) (P : Matrix n n ℂ) (t T : ℝ) :
    Matrix n n ℂ :=
  U T * (U t)ᴴ * P * U t * (U T)ᴴ

/-- **A gate whose evolution commutes with the fault preserves it** (Gottesman, p. 301: "When the
Hamiltonian commutes with the error, it doesn't matter when the error occurs relative to the
gate"): if every `U t` commutes with `P`, the effective error of `P` at any time is `P`. -/
theorem effErr_of_commute {n : Type*} [Fintype n] [DecidableEq n] (U : ℝ → Matrix n n ℂ)
    (P : Matrix n n ℂ) (hU : ∀ t, U t ∈ unitaryGroup n ℂ) (hc : ∀ t, U t * P = P * U t)
    (t T : ℝ) : effErr U P t T = P := by
  have h1 : (U t)ᴴ * P * U t = P := by
    rw [Matrix.mul_assoc, ← hc t, ← Matrix.mul_assoc, Matrix.conjTranspose_mul_of_mem_unitaryGroup
      (hU t),
      Matrix.one_mul]
  calc effErr U P t T = U T * ((U t)ᴴ * P * U t) * (U T)ᴴ := by
        simp only [effErr, Matrix.mul_assoc]
    _ = P := by rw [h1, hc T, Matrix.mul_assoc, Matrix.mul_conjTranspose_of_mem_unitaryGroup (hU T),
        Matrix.mul_one]

/-- The phase fault on the target is diagonal. -/
theorem z2_eq_diagonal : z2 = Matrix.diagonal fun x => if x.2 = 0 then 1 else -1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    <;> simp [z2, FinTwo.pauliZ_eq]

theorem z2_mul_self : z2 * z2 = 1 := by
  rw [z2_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  split_ifs <;> simp

/-- The controlled-`Z` gate `diag(1, 1, 1, -1)`. -/
def czM : TwoQubitMat := Matrix.diagonal fun x => if x = (1, 1) then -1 else 1

/-- **A diagonal implementation of controlled-`Z`**: the evolution under the diagonal Hamiltonian
`|11⟩⟨11|` (a `Z ⊗ Z` interaction up to local terms) for the time `t`. -/
noncomputable def czPath (t : ℝ) : TwoQubitMat :=
  Matrix.diagonal fun x => if x = (1, 1) then exp ((Real.pi * t : ℝ) * I) else 1

theorem czPath_mem (t : ℝ) : czPath t ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, czPath, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [Pi.star_apply]
  split_ifs with hx
  · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  · simp

/-- **Controlled-`Z` is bias-preserving on qubits**: its diagonal implementation `czPath` is a
continuous path of unitaries from `I` to `CZ` along which a phase fault on either qubit, at any
time, leaves exactly that phase fault (Gottesman, p. 301: "In the case of pure phase errors, that
means using diagonal Hamiltonians, such as two-qubit `Z ⊗ Z` interactions"). -/
theorem cz_biasPreserving (t : ℝ) : effErr czPath z2 t 1 = z2 := by
  refine effErr_of_commute czPath z2 czPath_mem (fun s => ?_) t 1
  rw [czPath, z2_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

/-- **No qubit implementation of `CNOT` is bias-preserving** (Gottesman, p. 301: "For qubits, this
is an unavoidable problem with CNOT gates"). Let `U` be any continuous path of two-qubit unitaries
from `I` (`t = 0`) to `CNOT` (`t = 1`). Then at some time `t ∈ [0, 1]` a phase fault on the target
leaves an effective error that is not diagonal, that is, not a combination of phase errors.

The proof is topological: if the effective error `E t` were diagonal for every `t`, its diagonal
entries would be `±1` (`E t` is a unitary involution) and continuous in `t`, hence constant; but
`E 0 = CNOT (I ⊗ Z) CNOT = Z ⊗ Z` and `E 1 = I ⊗ Z` differ at `|10⟩`. The bias-preserving `CNOT`s
of the book live in a larger (continuous-variable) state space, where the path can leave the
qubit subspace. -/
theorem no_biasPreserving_cnot (U : ℝ → TwoQubitMat) (hU : Continuous U)
    (hu : ∀ t, U t ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) (h0 : U 0 = 1) (h1 : U 1 = cnotM) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ¬ (effErr U z2 t 1).IsDiag := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  set k : Fin 2 × Fin 2 := (1, 0)
  have hsq : ∀ t, effErr U z2 t 1 * effErr U z2 t 1 = 1 := fun t => by
    have e : effErr U z2 t 1 * effErr U z2 t 1 = U 1 * (U t)ᴴ * z2 * (U t * ((U 1)ᴴ * U 1) *
        (U t)ᴴ) * z2 * U t * (U 1)ᴴ := by
      simp only [effErr, Matrix.mul_assoc]
    rw [e, Matrix.conjTranspose_mul_of_mem_unitaryGroup (hu 1), Matrix.mul_one,
      Matrix.mul_conjTranspose_of_mem_unitaryGroup (hu t), Matrix.mul_one,
      show U 1 * (U t)ᴴ * z2 * z2 * U t * (U 1)ᴴ = U 1 * ((U t)ᴴ * (z2 * z2) * U t) * (U 1)ᴴ by
        simp only [Matrix.mul_assoc],
      z2_mul_self, Matrix.mul_one, Matrix.conjTranspose_mul_of_mem_unitaryGroup (hu t),
        Matrix.mul_one,
      Matrix.mul_conjTranspose_of_mem_unitaryGroup (hu 1)]
  have hpm : ∀ t ∈ Set.Icc (0 : ℝ) 1, effErr U z2 t 1 k k = 1 ∨ effErr U z2 t 1 k k = -1 :=
    fun t ht => by
      have hd := hcon t ht
      have e : (effErr U z2 t 1 * effErr U z2 t 1) k k =
          effErr U z2 t 1 k k * effErr U z2 t 1 k k := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k (fun j _ hj => by rw [hd hj, mul_zero])
          (by simp)]
      rw [hsq t, Matrix.one_apply_eq] at e
      exact mul_self_eq_one_iff.mp e.symm
  have hcont : Continuous fun t => (effErr U z2 t 1 k k).re := by
    refine Complex.continuous_re.comp (Continuous.matrix_elem ?_ k k)
    unfold effErr
    exact ((((continuous_const.matrix_mul hU.matrix_conjTranspose).matrix_mul
      continuous_const).matrix_mul hU).matrix_mul continuous_const)
  have hf0 : (effErr U z2 0 1 k k).re = -1 := by
    rw [effErr, h0, h1, cnotM_conjTranspose]
    simp [k, cnotM, z2, p0, p1, FinTwo.pauliX_eq, FinTwo.pauliZ_eq,
      Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  have hf1 : (effErr U z2 1 1 k k).re = 1 := by
    rw [effErr, h1, cnotM_conjTranspose, cnotM_mul_self, Matrix.one_mul, Matrix.mul_assoc,
      cnotM_mul_self, Matrix.mul_one]
    simp [k, z2, FinTwo.pauliZ_eq]
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((effErr U z2 0 1 k k).re) ((effErr U z2 1 1 k k).re) by
      rw [hf0, hf1]; constructor <;> norm_num)
  have hft' : (effErr U z2 t 1 k k).re = 0 := hft
  rcases hpm t ht with h | h <;> rw [h] at hft' <;> norm_num at hft'

end Bias

/-! ### Injecting a state into the three-qubit phase code -/

section Inject

/-- A state of three qubits: the amplitude of `|a b c⟩`. -/
abbrev V3 : Type := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- The input of the encoder of the phase code: `|φ⟩` on qubit `0`, `|+⟩` (unnormalized) on
qubits `1` and `2`. -/
def encIn (φ : Fin 2 → ℂ) : V3 := fun a _ _ => φ a

/-- The phase faults `Z^{e₀} ⊗ Z^{e₁} ⊗ Z^{e₂}`. -/
def zOn3 (e₀ e₁ e₂ : Fin 2) (v : V3) : V3 := fun a b c =>
  (-1) ^ (e₀.val * a.val) * (-1) ^ (e₁.val * b.val) * (-1) ^ (e₂.val * c.val) * v a b c

/-- **The encoder of the phase code** (the gadget `PhaseTower.prepOpL false` with its input on
qubit `0`): `CNOT`s from qubits `1` and `2` into qubit `0`,
`|x₀ x₁ x₂⟩ ↦ |x₀ + x₁ + x₂, x₁, x₂⟩`. -/
def encode (v : V3) : V3 := fun a b c => v (a + b + c) b c

/-- **The encoded state**: `E |φ⟩` has the amplitude `φ (a + b + c)` at `|a b c⟩`, that is
`E (α|+⟩ + β|−⟩) = α|+++⟩ + β|−−−⟩` (up to normalization). The code space of the phase code is
spanned by `|+++⟩` and `|−−−⟩`; `E|0⟩` is the cat state `|0̄⟩` of `PhaseTower.prepOpL false`, and
`E (|0⟩ + i|1⟩)` is the encoded `|0̄⟩ + i|1̄⟩`. -/
theorem encode_encIn (φ : Fin 2 → ℂ) : encode (encIn φ) = fun a b c => φ (a + b + c) := rfl

/-- **Phase faults on the inputs of the encoder.** A phase fault `Z^{e₀}` on the injected qubit and
`Z^{e₁}`, `Z^{e₂}` on the `|+⟩` qubits, before the `CNOT`s, leave `E (Z^{e₀} |φ⟩)` with the
phase errors `Z^{e₁}` and `Z^{e₂}` on qubits `1` and `2` only: the faults on the `|+⟩` qubits
are single (correctable) phase errors, while a phase fault on the injected qubit is the logical
error `Z̄ = Z ⊗ Z ⊗ Z` acting as `Z` on `|φ⟩`. -/
theorem encode_faults (φ : Fin 2 → ℂ) (e₀ e₁ e₂ : Fin 2) :
    encode (zOn3 e₀ e₁ e₂ (encIn φ)) = zOn3 0 e₁ e₂ (encode (encIn (ppow FinTwo.pauliZ e₀ *ᵥ φ))) :=
      by
  funext a b c
  simp only [encode, zOn3, encIn, ppow_pZ_mulVec, neg_one_pow_fin_add, Fin.val_zero, zero_mul,
    pow_zero, one_mul]
  ring

/-- **A phase fault on `|0⟩` is harmless**: `Z |0⟩ = |0⟩`, so the encoder of `|0̄⟩`
(`PhaseTower.prepOpL false`) tolerates a phase fault on its injected qubit. -/
theorem encode_faults_zero (e₀ e₁ e₂ : Fin 2) :
    encode (zOn3 e₀ e₁ e₂ (encIn ![1, 0])) = zOn3 0 e₁ e₂ (encode (encIn ![1, 0])) := by
  rw [encode_faults]
  congr 3
  funext x
  fin_cases e₀ <;> fin_cases x <;>
    simp [ppow, FinTwo.pauliZ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply]

/-- **A phase fault on `|0⟩ + i|1⟩` is a logical error**: `Z (|0⟩ + i|1⟩) = |0⟩ - i|1⟩` is
orthogonal to `|0⟩ + i|1⟩`, and so are their encodings. Injection of `|0̄⟩ + i|1̄⟩` into the phase
code is therefore not fault tolerant: it needs distillation (Gottesman, p. 304: by the
seven-qubit code, whose transversal `R_{π/4}` is a logical gate,
`ColorCode2D.tri7_transversalS`). -/
theorem encode_yAnc_fault_orthogonal :
    ∑ a, ∑ b, ∑ c, star (encode (encIn yAnc) a b c) *
      encode (encIn (ppow FinTwo.pauliZ 1 *ᵥ yAnc)) a b c = 0 := by
  simp [encode, encIn, yAnc, ppow, FinTwo.pauliZ_eq, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

end Inject

/-! ### Figure 15.10 on the phase code -/

section Encoded

/-- A word on a block of three qubits. -/
abbrev B3 : Type := Fin 2 × Fin 2 × Fin 2

/-- The parity of a word. -/
def par (x : B3) : Fin 2 := x.1 + x.2.1 + x.2.2

/-- The sign `(-1)^{e · x}` of the phase fault `Z^e` on the basis state `|x⟩`. -/
def sgn (e x : B3) : ℂ :=
  (-1) ^ (e.1.val * x.1.val) * (-1) ^ (e.2.1.val * x.2.1.val) * (-1) ^ (e.2.2.val * x.2.2.val)

/-- **The encoding in the phase code** (`encode_encIn`): `|φ̄⟩` has the amplitude `φ (par x)`. -/
def enc (φ : Fin 2 → ℂ) : B3 → ℂ := fun x => φ (par x)

/-- A state of two blocks: the amplitude of `|x⟩|y⟩`. -/
abbrev V6 : Type := B3 → B3 → ℂ

/-- The phase faults `Z^e` on the first block. -/
def zD (e : B3) (v : V6) : V6 := fun x y => sgn e x * v x y

/-- The phase faults `Z^e` on the second block. -/
def zA (e : B3) (v : V6) : V6 := fun x y => sgn e y * v x y

/-- The phase faults `Z^e` on one block. -/
def zB (e : B3) (u : B3 → ℂ) : B3 → ℂ := fun y => sgn e y * u y

/-- **The transversal `CNOT`** from the first block into the second, the logical `CNOT` of the
phase code (`PhaseTower.cnotOpL`). -/
def tcnot (v : V6) : V6 := fun x y => v x (y + x)

/-- **The transversal `X` measurement of the first block** with the outcomes `m`, the logical `X`
measurement of the phase code (`PhaseTower.measOpL true`, decoded by majority): the projection
`⨂ᵢ (⟨0| + (-1)^{mᵢ} ⟨1|)` of the first block. -/
def txMeas (m : B3) (v : V6) : B3 → ℂ := fun y => ∑ x, sgn m x * v x y

/-- The outcome words of the repetition code. -/
def IsConst (m : B3) : Prop := m.1 = m.2.1 ∧ m.2.1 = m.2.2

instance (m : B3) : Decidable (IsConst m) := by unfold IsConst; infer_instance

/-- The majority of three bits. -/
def maj (m : B3) : Fin 2 := if m.1 = m.2.1 then m.1 else m.2.2

/-- The number of phase faults of a pattern. -/
def wt (e : B3) : ℕ := e.1.val + e.2.1.val + e.2.2.val

theorem par_add (x y : B3) : par (x + y) = par x + par y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨d, e, f⟩ := y
  simp only [par, Prod.mk_add_mk]; abel

theorem sgn_add (e f x : B3) : sgn (e + f) x = sgn e x * sgn f x := by
  obtain ⟨a, b, c⟩ := e; obtain ⟨d, g, h⟩ := f
  simp only [sgn, Prod.mk_add_mk, neg_one_pow_add_fin]; ring

theorem sgn_add_right (e x y : B3) : sgn e (x + y) = sgn e x * sgn e y := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨d, g, h⟩ := y
  simp only [sgn, Prod.mk_add_mk, neg_one_pow_fin_add]; ring

theorem wt_add_le (e f : B3) : wt (e + f) ≤ wt e + wt f := by
  obtain ⟨a, b, c⟩ := e; obtain ⟨d, g, h⟩ := f
  simp only [wt, Prod.mk_add_mk]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases g <;>
    fin_cases h <;> simp

/-- **The sum of a parity function against the signs of an outcome word**: it vanishes unless the
word is a codeword `(μ, μ, μ)` of the repetition code, and then it is `4 (F 0 + (-1)^μ F 1)`. -/
theorem sum_sgn_par (m : B3) (F : Fin 2 → ℂ) :
    ∑ x, sgn m x * F (par x) =
      if IsConst m then 4 * (F 0 + (-1) ^ m.1.val * F 1) else 0 := by
  obtain ⟨a, b, c⟩ := m
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sgn, par, IsConst]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> ring

/-- **Figure 15.10 on the phase code, fault-free.** Encode `|ψ⟩` and `|0⟩ + i|1⟩` in the phase code,
apply the transversal `CNOT` and the transversal `X` measurement of the first block with the
outcomes `m`. Unless `m` is a codeword `(μ, μ, μ)` the branch has amplitude `0`; for `m = (μ, μ, μ)`
the second block holds the encoding of `Y^{1-μ} Q |ψ⟩` (times `4 √2`). -/
theorem encQ_ideal (ψ : Fin 2 → ℂ) (m : B3) :
    txMeas m (tcnot fun x y => enc ψ x * enc yAnc y) =
      if IsConst m then (4 : ℂ) • enc ((ppow FinTwo.pauliY (1 - m.1) * qU) *ᵥ ψ) else 0 := by
  funext y
  have e : txMeas m (tcnot fun x y => enc ψ x * enc yAnc y) y =
      ∑ x, sgn m x * (fun s => ψ s * yAnc (par y + s)) (par x) := by
    simp only [txMeas, tcnot, enc, par_add]
  rw [e, sum_sgn_par (F := fun s => ψ s * yAnc (par y + s))]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, enc]
    rw [← fig1510]
    simp [xMeas1, cnot12, prod2]
  · rfl

/-- A phase fault on the target of the transversal `CNOT` is a phase fault on both blocks after
it; one on the control commutes with it. -/
theorem tcnot_zA (e : B3) (v : V6) : tcnot (zA e v) = zD e (zA e (tcnot v)) := by
  funext x y; simp only [tcnot, zA, zD, sgn_add_right]; ring

theorem tcnot_zD (e : B3) (v : V6) : tcnot (zD e v) = zD e (tcnot v) := rfl

/-- A phase fault before the transversal `X` measurement flips its outcomes. -/
theorem txMeas_zD (m e : B3) (v : V6) : txMeas m (zD e v) = txMeas (m + e) v := by
  funext y; simp only [txMeas, zD, sgn_add, mul_assoc]

theorem txMeas_zA (m e : B3) (v : V6) : txMeas m (zA e v) = zB e (txMeas m v) := by
  funext y; simp only [txMeas, zA, zB, Finset.mul_sum]; congr 1; funext x; ring

/-- **Figure 15.10 on the phase code, with phase faults.** Phase faults `Z^a` on the data block and
`Z^b` on the ancilla block before the transversal `CNOT`, and `Z^c`, `Z^d` after it: the branch
of the outcomes `m` is that of the fault-free gadget with the outcomes `m + a + b + c`, with the
phase errors `Z^{b+d}` on the output block. -/
theorem encQ_faults (ψ : Fin 2 → ℂ) (a b c d m : B3) :
    txMeas m (zD c (zA d (tcnot fun x y => zB a (enc ψ) x * zB b (enc yAnc) y))) =
      zB (b + d) (txMeas (m + a + b + c) (tcnot fun x y => enc ψ x * enc yAnc y)) := by
  have e : (fun x y => zB a (enc ψ) x * zB b (enc yAnc) y) =
      zD a (zA b fun x y => enc ψ x * enc yAnc y) := by
    funext x y; simp only [zB, zD, zA]; ring
  rw [e, tcnot_zD, tcnot_zA, txMeas_zD, txMeas_zA, txMeas_zD, txMeas_zD]
  funext y
  simp only [zB, txMeas, zA, sgn_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- With at most one phase fault, a codeword shifted by the faults decodes by majority to the
codeword. -/
theorem maj_of_wt_le_one (m e : B3) (he : wt e ≤ 1) (hc : IsConst (m + e)) :
    maj m = (m + e).1 := by
  obtain ⟨a, b, c⟩ := m
  obtain ⟨d, f, g⟩ := e
  simp only [wt, IsConst, Prod.mk_add_mk] at he hc ⊢
  revert he hc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases f <;>
    fin_cases g <;> simp [maj]

/-- **The `Q` gadget of the phase code tolerates one phase fault** (Gottesman, Section 15.7.2,
Figure 15.10 with the logical `CNOT` and `X` measurement of the phase code). If the gadget has at
most one phase fault (on either block, before or after the transversal `CNOT`), every outcome
word `m` of positive probability decodes by majority to the logical outcome, and after the
logical frame correction `Y^{1 - maj m}` the output block is the encoding of `Q |ψ⟩` up to at
most one phase error `Z^{b+d}` (corrected by the next EC gadget). -/
theorem encQ_single_fault (ψ : Fin 2 → ℂ) (a b c d m : B3) (hw : wt a + wt b + wt c + wt d ≤ 1)
    (hm : txMeas m (zD c (zA d (tcnot fun x y => zB a (enc ψ) x * zB b (enc yAnc) y))) ≠ 0) :
    wt (b + d) ≤ 1 ∧
      txMeas m (zD c (zA d (tcnot fun x y => zB a (enc ψ) x * zB b (enc yAnc) y))) =
        zB (b + d) ((4 : ℂ) • enc ((ppow FinTwo.pauliY (1 - maj m) * qU) *ᵥ ψ)) := by
  have hwbd : wt (b + d) ≤ 1 := (wt_add_le b d).trans (by omega)
  have hwe : wt (a + b + c) ≤ 1 :=
    ((wt_add_le _ _).trans (Nat.add_le_add_right (wt_add_le _ _) _)).trans (by omega)
  rw [encQ_faults, encQ_ideal] at hm ⊢
  have hc : IsConst (m + a + b + c) := by
    by_contra hn
    simp only [hn, ↓reduceIte] at hm
    exact hm (funext fun y => by simp [zB])
  simp only [hc, ↓reduceIte]
  have hmaj : maj m = (m + a + b + c).1 := by
    rw [show m + a + b + c = m + (a + b + c) by abel] at hc ⊢
    exact maj_of_wt_le_one m _ hwe hc
  exact ⟨hwbd, by rw [hmaj]⟩

/-- **The hypotheses of `encQ_single_fault` are met**: without faults, on `|ψ⟩ = |0⟩`, the branch of
the outcomes `(0, 0, 0)` is not zero. -/
theorem encQ_branch_ne_zero :
    txMeas 0 (zD 0 (zA 0 (tcnot fun x y => zB 0 (enc ![1, 0]) x * zB 0 (enc yAnc) y))) ≠ 0 := by
  rw [encQ_faults, encQ_ideal]
  intro h
  have h0 := congrFun h 0
  simp [zB, sgn, IsConst, enc, par, ppow, FinTwo.pauliY_eq, qU] at h0

end Encoded

/-! ### The seven-qubit code: transversal `R_{π/4}` is a logical `R_{-π/4}` -/

section Seven

/-- The rows of the check matrix of the `[7, 4]` Hamming code: column `j` is the binary expansion
of `j + 1`. -/
def hamRow (r : Fin 3) (j : Fin 7) : Bool := Nat.testBit (j.val + 1) r.val

/-- The parity of `x` on the row `r`. -/
def hamPar (r : Fin 3) (x : Fin 7 → Bool) : Bool :=
  (List.finRange 7).foldl (fun acc j => xor acc (x j && hamRow r j)) false

/-- The words of the Hamming code, the computational basis states of the code space of the
seven-qubit code (`|0̄⟩` the even ones, `|1̄⟩` the odd ones). -/
def IsHam (x : Fin 7 → Bool) : Prop := ∀ r, hamPar r x = false

instance (x : Fin 7 → Bool) : Decidable (IsHam x) := by unfold IsHam; infer_instance

/-- The Hamming weight. -/
def hwt (x : Fin 7 → Bool) : ℕ := (List.finRange 7).countP fun j => x j

/-- **The weights of the Hamming code are `0, 4` (even words) and `3, 7` (odd words)**: every word
has weight `0` or `3` modulo `4`, according to its parity. -/
theorem hwt_mod_four : ∀ x : Fin 7 → Bool, IsHam x →
    (hwt x % 2 = 0 ∧ hwt x % 4 = 0) ∨ (hwt x % 2 = 1 ∧ hwt x % 4 = 3) := by
  decide +kernel

/-- **Transversal `S` is the logical `S†` on the seven-qubit code** (Gottesman, p. 304: "the
transversal `R_{π/4}` does a logical `R_{-π/4}`", the ingredient of the distillation of
`|0⟩ + i|1⟩` by the seven-qubit code): `S^{⊗7}` multiplies a codeword `|x⟩` by `i^{|x|}`, which is
`1` on the even words (`|0̄⟩`) and `-i` on the odd words (`|1̄⟩`). -/
theorem transversalS_phase (x : Fin 7 → Bool) (hx : IsHam x) :
    I ^ hwt x = (-I) ^ (hwt x % 2) := by
  rw [pow_eq_pow_mod (hwt x) Complex.I_pow_four]
  rcases hwt_mod_four x hx with ⟨h2, h4⟩ | ⟨h2, h4⟩
  · rw [h4, h2, pow_zero, pow_zero]
  · rw [h4, h2]
    norm_num [pow_succ, Complex.I_sq]

end Seven

end PhaseCodeGates
