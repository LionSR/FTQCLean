/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.QuditGenerationAll
import FTQCLean.FT.GateTeleportation
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# Teleporting a phase gate by a `ZZ` measurement

Bravyi and Kitaev (quant-ph/0403025, §3) apply the phase gate `R_θ = Λ(e^{iθ}) = diag(1, e^{iθ})`
to a qubit `|ψ⟩ = a|0⟩ + b|1⟩` using only the resource state `|A_θ⟩ = |0⟩ + e^{iθ}|1⟩`, a
measurement of `Z ⊗ Z` and a `CNOT`. After the measurement with outcome `+1` and the `CNOT` the
state is `R_θ|ψ⟩ ⊗ |0⟩`; with outcome `−1` it is `e^{iθ} R_{−θ}|ψ⟩ ⊗ |1⟩`. In the second case a
correction `R_{2θ}` turns `R_{−θ}` into `R_θ`; for `θ = π/4` it is the Clifford phase gate `S`.

The two-qubit register is `Fin 2 → F2` with the data qubit `0` and the resource qubit `1`, as in
`FTQCLean.FT.GateTeleportation`; one-qubit matrices are indexed by `F2`.

Source: S. Bravyi, A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy
ancillas*, PRA 71 (2005) 022316, arXiv:quant-ph/0403025v2, §3.

## Main definitions

* `FT.Magic.phaseRot θ`: the gate `R_θ = diag(1, e^{iθ})`.
* `FT.Magic.aState θ`: the resource state `|A_θ⟩ = |0⟩ + e^{iθ}|1⟩`.

## Main statements

* `FT.Magic.measProj_ofZ_mulVec`: measuring a `Z`-type Pauli operator keeps the components of
  the right parity.
* `FT.Magic.zz_teleportation_zero`, `FT.Magic.zz_teleportation_one`,
  `FT.Magic.phaseRot_two_mul_phaseRot_neg`: the protocol.
* `FT.Magic.phaseRot_pi_div_two`: `R_{π/2} = S`, the gate `Qudit.sGate 2`.
-/

open Matrix

namespace FT

namespace Magic

/-! ### Measurement of `Z`-type Pauli operators -/

section Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measuring the `Z`-type Pauli operator `Z^z` with outcome `(−1)^m` keeps the components on the
strings `s` with `z · s = m`. For `z = (1, 1)` on two qubits this is the measurement of `Z ⊗ Z`
(Bravyi–Kitaev, quant-ph/0403025, §3). -/
theorem measProj_ofZ_mulVec (z : ι → F2) (m : F2) (v : (ι → F2) → ℂ) :
    Pauli.measProj (Pauli.ofZ z) m *ᵥ v = fun s => if z ⬝ᵥ s = m then v s else 0 := by
  funext s
  rw [Pauli.measProj, smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply,
    AncillaMeas.toMatrix_mulVec_apply]
  simp only [Pauli.signed, GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, add_zero,
    zero_add, smul_eq_mul]
  generalize z ⬝ᵥ s = c
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl] <;> ring

end Measure

/-! ### The phase gate `R_θ` and the teleportation protocol -/

/-- The phase gate `R_θ = Λ(e^{iθ}) = diag(1, e^{iθ})` (Bravyi–Kitaev, quant-ph/0403025, §3).
It differs from `Qubit.rot` by a global phase (`FT.Magic.phaseRot_eq_rot`). -/
noncomputable def phaseRot (θ : ℝ) : Matrix F2 F2 ℂ :=
  diagonal fun a => Complex.exp (θ * Complex.I) ^ a.val

/-- The resource state `|A_θ⟩ = |0⟩ + e^{iθ}|1⟩`, unnormalized (Bravyi–Kitaev,
quant-ph/0403025, §3). -/
noncomputable def aState (θ : ℝ) : F2 → ℂ := fun a => Complex.exp (θ * Complex.I) ^ a.val

private theorem exp_val_add_one (θ : ℝ) (a : F2) :
    Complex.exp (θ * Complex.I) ^ (a + 1).val =
      Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [show (0 + 1 : F2) = 1 from rfl, show (1 : F2).val = 1 from rfl]
  · simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl, ← Complex.exp_add]

/-- `R_θ` is `e^{iθ/2}` times the rotation `Qubit.rot (θ/2) = diag(e^{−iθ/2},
e^{iθ/2})`. -/
theorem phaseRot_eq_rot (θ : ℝ) :
    phaseRot θ = Complex.exp ((θ / 2 : ℝ) * Complex.I) • Qubit.rot (θ / 2) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [phaseRot, Qubit.rot, show (1 : F2).val = 1 from rfl, ← Complex.exp_add]
  ring_nf

/-- `R_{π/2} = S`: for `θ = π/4` the correction `R_{2θ}` is the Clifford phase gate (Bravyi–Kitaev,
quant-ph/0403025, §3). -/
theorem phaseRot_pi_div_two : phaseRot (Real.pi / 2) = Qudit.sGate 2 := by
  have h : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  rw [phaseRot, Qudit.sGate, h]

/-- The correction: `R_{2θ} R_{−θ} = R_θ` (Bravyi–Kitaev, quant-ph/0403025, §3). -/
theorem phaseRot_two_mul_phaseRot_neg (θ : ℝ) :
    phaseRot (2 * θ) * phaseRot (-θ) = phaseRot θ := by
  rw [phaseRot, phaseRot, phaseRot, diagonal_mul_diagonal]
  congr 1
  funext a
  rw [← mul_pow, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **`ZZ`-measurement teleportation, outcome `+1`.** Measuring `Z ⊗ Z` on `|ψ⟩ ⊗ |A_θ⟩` with
outcome `+1` and applying `CNOT` gives `R_θ|ψ⟩ ⊗ |0⟩` (Bravyi–Kitaev, quant-ph/0403025, §3). -/
theorem zz_teleportation_zero (θ : ℝ) (ψ : F2 → ℂ) :
    Clifford.cnot 0 1 *ᵥ (Pauli.measProj (Pauli.ofZ 1) 0 *ᵥ
        GateTeleportation.tensorVec ψ (aState θ)) =
      GateTeleportation.tensorVec (phaseRot θ *ᵥ ψ) GateTeleportation.ketZero := by
  funext s
  rw [GateTeleportation.cnot_mulVec_apply (by decide), measProj_ofZ_mulVec]
  simp only [GateTeleportation.tensorVec, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), dotProduct, Fin.sum_univ_two,
    Pi.one_apply, one_mul, phaseRot, mulVec_diagonal, aState, GateTeleportation.ketZero,
    Pi.single_apply]
  generalize s 0 = x
  generalize s 1 = y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [show (1 + 1 : F2) = 0 from rfl]
  ring

/-- **`ZZ`-measurement teleportation, outcome `−1`.** Measuring `Z ⊗ Z` on `|ψ⟩ ⊗ |A_θ⟩` with
outcome `−1` and applying `CNOT` gives `e^{iθ} R_{−θ}|ψ⟩ ⊗ |1⟩`; the correction `R_{2θ}` then
gives `R_θ|ψ⟩` (`FT.Magic.phaseRot_two_mul_phaseRot_neg`) (Bravyi–Kitaev, quant-ph/0403025,
§3). -/
theorem zz_teleportation_one (θ : ℝ) (ψ : F2 → ℂ) :
    Clifford.cnot 0 1 *ᵥ (Pauli.measProj (Pauli.ofZ 1) 1 *ᵥ
        GateTeleportation.tensorVec ψ (aState θ)) =
      Complex.exp (θ * Complex.I) •
        GateTeleportation.tensorVec (phaseRot (-θ) *ᵥ ψ) GateTeleportation.ketOne := by
  have he : Complex.exp (θ * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; push_cast; ring_nf
  funext s
  rw [GateTeleportation.cnot_mulVec_apply (by decide), measProj_ofZ_mulVec]
  simp only [GateTeleportation.tensorVec, Function.update_self,
    Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide), dotProduct, Fin.sum_univ_two,
    Pi.one_apply, one_mul, phaseRot, mulVec_diagonal, aState, GateTeleportation.ketOne,
    Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  generalize s 0 = x
  generalize s 1 = y
  generalize Complex.exp (θ * Complex.I) = e at he ⊢
  generalize Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = e' at he ⊢
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]
  · ring
  · linear_combination (-ψ 1) * he

end Magic

end FT
