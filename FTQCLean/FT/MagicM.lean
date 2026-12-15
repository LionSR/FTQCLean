/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CatState
import FTQCLean.FT.GateTeleportation
import FTQCLean.Quantum.Channel.Noise

/-!
# Teleporting `R_θ` by a `ZZ` measurement, and the magic state `|M⟩`

Bravyi and Kitaev's protocol applies the phase gate `R_θ = diag(1, e^{iθ})` to a qubit
`|ψ⟩ = a|0⟩ + b|1⟩` using only the resource state `|A_θ⟩ = |0⟩ + e^{iθ}|1⟩`, a measurement of
`Z ⊗ Z`, a `CNOT` and the correction `R_{2θ}`. After the measurement with outcome `+1` and the
`CNOT` the state is `R_θ|ψ⟩ ⊗ |0⟩`; with outcome `−1` it is `e^{iθ} R_{−θ}|ψ⟩ ⊗ |1⟩`, and the
correction `R_{2θ}` turns `R_{−θ}` into `R_θ`. For `θ = π/4` the correction `R_{π/2}` is the
phase gate `S`.

The magic state `|M⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` is the `+1` eigenvector of the Hermitian unitary
`V = e^{−iπ/4} S X = e^{−iπ/4}|0⟩⟨1| + e^{iπ/4}|1⟩⟨0|`; the projection `(I + V)/2` is
`|M⟩⟨M|`, which is why measuring `V` and keeping outcome `+1` prepares `|M⟩`.

Registers. The two-qubit register is `Fin 2 → F2` with the data qubit `0` and the resource qubit
`1`, as in `FTQCLean.FT.GateTeleportation`; one-qubit matrices are indexed by `F2`.

**Local fix (sign of the angle).** For outcome `−1` the notes print
`CNOT|Ψ⟩ = e^{iθ}(a|0⟩ + b e^{−iθ}|1⟩) ⊗ |1⟩ = R_θ|ψ⟩ ⊗ |1⟩`; the vector in parentheses is
`R_{−θ}|ψ⟩`, not `R_θ|ψ⟩`, which is what the subsequent correction `R_{2θ}` requires. We state
`e^{iθ} R_{−θ}|ψ⟩ ⊗ |1⟩` (`FT.Magic.zz_teleportation_one`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2 ("Clifford gates with magic
states", the protocol of Bravyi and Kitaev) and §2.3 (the magic state `|M⟩` and `V`); the same
protocol in the notes "Clifford unitaries, universal computation with magic states" (2025), §2.

## Main definitions

* `FT.Magic.phaseRot θ`: the gate `R_θ = diag(1, e^{iθ})`; `FT.Magic.sGate`: `S = diag(1, i)`.
* `FT.Magic.aState θ`: the resource state `|A_θ⟩ = |0⟩ + e^{iθ}|1⟩`.
* `FT.Magic.magicM`, `FT.Magic.vGate`: `|M⟩` and `V`.

## Main statements

* `FT.Magic.measProj_ofZ_mulVec`: measuring a `Z`-type Pauli operator keeps the components of
  the right parity.
* `FT.Magic.zz_teleportation_zero`, `FT.Magic.zz_teleportation_one`,
  `FT.Magic.phaseRot_two_mul_phaseRot_neg`: the protocol.
* `FT.Magic.phaseRot_pi_div_two`: `R_{π/2} = S`.
* `FT.Magic.vGate_eq_single`, `FT.Magic.vGate_mulVec_magicM`, `FT.Magic.vGate_mul_self`,
  `FT.Magic.conjTranspose_vGate`, `FT.Magic.vGate_eq_pauliX_add_pauliY`,
  `FT.Magic.half_one_add_vGate`: the properties of `V` and `|M⟩`.
* `FT.Magic.magicM_eq_smul_magicStateT`: `|M⟩` is the magic state `R_{π/8}|+⟩` of
  `FTQCLean.FT.GateTeleportation` up to a global phase.
-/

open Matrix

namespace FT

namespace Magic

/-! ### Measurement of `Z`-type Pauli operators -/

section Measure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measuring the `Z`-type Pauli operator `Z^z` with outcome `(−1)^m` keeps the components on the
strings `s` with `z · s = m`. For `z = (1, 1)` on two qubits this is the measurement of `Z ⊗ Z`
(Trivedi, NAT3045 (2026), Part 3, §2). -/
theorem measProj_ofZ_mulVec (z : ι → F2) (m : F2) (v : (ι → F2) → ℂ) :
    Pauli.measProj (Pauli.ofZ z) m *ᵥ v = fun s => if z ⬝ᵥ s = m then v s else 0 := by
  funext s
  rw [Pauli.measProj, smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply,
    Pauli.toMatrix_mulVec_apply]
  simp only [Pauli.signed, GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, add_zero,
    zero_add, smul_eq_mul]
  generalize z ⬝ᵥ s = c
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl] <;> ring

end Measure

/-! ### The phase gate `R_θ` and the teleportation protocol -/

/-- The phase gate `R_θ = diag(1, e^{iθ})` of the notes (Trivedi, NAT3045 (2026), Part 3, §2).
It differs from the library's `Qubit.rot` by a global phase (`FT.Magic.phaseRot_eq_rot`). -/
noncomputable def phaseRot (θ : ℝ) : Matrix F2 F2 ℂ :=
  diagonal fun a => Complex.exp (θ * Complex.I) ^ a.val

/-- The resource state `|A_θ⟩ = |0⟩ + e^{iθ}|1⟩`, unnormalized as in the notes (Trivedi, NAT3045
(2026), Part 3, §2). -/
noncomputable def aState (θ : ℝ) : F2 → ℂ := fun a => Complex.exp (θ * Complex.I) ^ a.val

/-- The phase gate `S = diag(1, i)`. -/
noncomputable def sGate : Matrix F2 F2 ℂ := diagonal fun a => Complex.I ^ a.val

private theorem exp_val_add_one (θ : ℝ) (a : F2) :
    Complex.exp (θ * Complex.I) ^ (a + 1).val =
      Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [show (0 + 1 : F2) = 1 from rfl, show (1 : F2).val = 1 from rfl]
  · simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl, ← Complex.exp_add]

/-- `R_θ` is `e^{iθ/2}` times the library's rotation `Qubit.rot (θ/2) = diag(e^{−iθ/2},
e^{iθ/2})`. -/
theorem phaseRot_eq_rot (θ : ℝ) :
    phaseRot θ = Complex.exp ((θ / 2 : ℝ) * Complex.I) • Qubit.rot (θ / 2) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [phaseRot, Qubit.rot, show (1 : F2).val = 1 from rfl, ← Complex.exp_add]
  ring_nf

/-- `R_{π/2} = S`: for `θ = π/4` the correction `R_{2θ}` is the Clifford phase gate (Trivedi,
NAT3045 (2026), Part 3, §2). -/
theorem phaseRot_pi_div_two : phaseRot (Real.pi / 2) = sGate := by
  have h : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  rw [phaseRot, sGate, h]

/-- The correction: `R_{2θ} R_{−θ} = R_θ` (Trivedi, NAT3045 (2026), Part 3, §2). -/
theorem phaseRot_two_mul_phaseRot_neg (θ : ℝ) :
    phaseRot (2 * θ) * phaseRot (-θ) = phaseRot θ := by
  rw [phaseRot, phaseRot, phaseRot, diagonal_mul_diagonal]
  congr 1
  funext a
  rw [← mul_pow, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **`ZZ`-measurement teleportation, outcome `+1`.** Measuring `Z ⊗ Z` on `|ψ⟩ ⊗ |A_θ⟩` with
outcome `+1` and applying `CNOT` gives `R_θ|ψ⟩ ⊗ |0⟩` (Trivedi, NAT3045 (2026), Part 3, §2). -/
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
gives `R_θ|ψ⟩` (`FT.Magic.phaseRot_two_mul_phaseRot_neg`) (Trivedi, NAT3045 (2026), Part 3, §2).

**Local fix (sign of the angle):** the notes print `R_θ|ψ⟩ ⊗ |1⟩` for this state; the vector they
compute, `e^{iθ}(a|0⟩ + b e^{−iθ}|1⟩)`, is `e^{iθ} R_{−θ}|ψ⟩`; recorded in
`docs/paper-gaps/trivedi_zz_teleportation_phase.tex`. -/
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

/-! ### The magic state `|M⟩` and the operator `V` -/

/-- The phase `ω = e^{iπ/4}`. -/
noncomputable def omega : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

/-- The phase `ω̄ = e^{−iπ/4}`. -/
noncomputable def omegaBar : ℂ := Complex.exp (-(Real.pi / 4) * Complex.I)

/-- `ω̄` is the complex conjugate of `ω`. -/
@[simp] theorem conj_omega : starRingEnd ℂ omega = omegaBar := by
  rw [omega, omegaBar, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

@[simp] theorem conj_omegaBar : starRingEnd ℂ omegaBar = omega := by
  rw [← conj_omega, Complex.conj_conj]

@[simp] theorem star_omega : star omega = omegaBar := conj_omega

@[simp] theorem star_omegaBar : star omegaBar = omega := conj_omegaBar

private theorem omega_mul_omega : omega * omega = Complex.I := by
  rw [omega, ← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  ring

@[simp] private theorem omegaBar_mul_omega : omegaBar * omega = 1 := by
  rw [omega, omegaBar, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

@[simp] private theorem omega_mul_omegaBar : omega * omegaBar = 1 := by
  rw [mul_comm, omegaBar_mul_omega]

private theorem omegaBar_mul_I : omegaBar * Complex.I = omega := by
  rw [← omega_mul_omega, ← mul_assoc, omegaBar_mul_omega, one_mul]

private theorem omega_eq : omega = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
  have hc : Complex.cos (Real.pi / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Real.cos_pi_div_four, Complex.ofReal_cos]; push_cast; ring_nf
  have hs : Complex.sin (Real.pi / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Real.sin_pi_div_four, Complex.ofReal_sin]; push_cast; ring_nf
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  rw [omega, Complex.exp_mul_I, hc, hs]
  field_simp
  push_cast
  linear_combination (1 + Complex.I) * h2 / 2

private theorem omegaBar_eq : omegaBar = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) := by
  rw [← conj_omega, omega_eq, map_mul, map_inv₀, Complex.conj_ofReal, map_add, map_one,
    Complex.conj_I, sub_eq_add_neg]

/-- The magic state `|M⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
noncomputable def magicM : F2 → ℂ := fun a => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * omega ^ a.val

/-- `|M⟩` is the magic state `GateTeleportation.magicStateT = R_{π/8} |+⟩` of
`FTQCLean.FT.GateTeleportation` up to the global phase `e^{iπ/8}`: the notes normalize the
`|0⟩` amplitude to be real. -/
theorem magicM_eq_smul_magicStateT :
    magicM = Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) • GateTeleportation.magicStateT := by
  funext a
  rw [Pi.smul_apply, smul_eq_mul, GateTeleportation.magicStateT_apply, magicM, omega]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [← mul_assoc, ← Complex.exp_add]
    simp only [ZMod.val_zero, pow_zero, zero_add, pow_one, mul_one]
    rw [show ((Real.pi / 8 : ℝ) : ℂ) * Complex.I + -1 * ((Real.pi / 8 : ℝ) : ℂ) * Complex.I = 0 by
      ring, Complex.exp_zero, one_mul]
  · rw [← mul_assoc, ← Complex.exp_add, mul_comm]
    simp only [show (1 : F2).val = 1 from rfl, pow_one, show 1 + 1 = 2 from rfl, neg_one_sq,
      one_mul]
    congr 2
    push_cast
    ring

/-- The operator `V = e^{−iπ/4} S X` (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
noncomputable def vGate : Matrix F2 F2 ℂ := omegaBar • (sGate * Matrix.pauliX)

/-- **`V = e^{−iπ/4}|0⟩⟨1| + e^{iπ/4}|1⟩⟨0|`** (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem vGate_eq_single : vGate = Matrix.single 0 1 omegaBar + Matrix.single 1 0 omega := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [vGate, sGate, Matrix.pauliX, Matrix.mul_apply, show (1 + 1 : F2) = 0 from rfl,
      show (1 : F2).val = 1 from rfl, show (0 : F2) ≠ 1 by decide, omegaBar_mul_I]

private theorem vGate_apply (a b : F2) :
    vGate a b = if a = 0 ∧ b = 1 then omegaBar else if a = 1 ∧ b = 0 then omega else 0 := by
  rw [vGate_eq_single]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (0 : F2) ≠ 1 by decide]

/-- **`|M⟩` is the `+1` eigenvector of `V`** (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem vGate_mulVec_magicM : vGate *ᵥ magicM = magicM := by
  funext a
  simp only [mulVec, dotProduct, F2.sum_univ_two, vGate_apply, magicM]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [show (0 : F2) ≠ 1 by decide, show (1 : F2).val = 1 from rfl]
  · linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * omegaBar_mul_omega
  · ring

/-- `|M⟩` is normalized. -/
theorem star_magicM_dotProduct : star magicM ⬝ᵥ magicM = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ :=
    Complex.invSqrtTwo_mul_self
  simp only [dotProduct, F2.sum_univ_two, Pi.star_apply, magicM, show (0 : F2).val = 0 from rfl,
    show (1 : F2).val = 1 from rfl, pow_zero, pow_one, mul_one]
  simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, conj_omega]
  linear_combination (1 + omegaBar * omega) * h2 + 2⁻¹ * omegaBar_mul_omega

/-- **`V² = I`** (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem vGate_mul_self : vGate * vGate = 1 := by
  ext a b
  simp only [Matrix.mul_apply, F2.sum_univ_two, vGate_apply, Matrix.one_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (0 : F2) ≠ 1 by decide]

/-- **`V` is Hermitian** (Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem conjTranspose_vGate : vGateᴴ = vGate := by
  ext a b
  simp only [conjTranspose_apply, vGate_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (0 : F2) ≠ 1 by decide]

/-- `V = (X + Y)/√2`. -/
theorem vGate_eq_pauliX_add_pauliY :
    vGate = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (Matrix.pauliX + Matrix.pauliY) := by
  ext a b
  rw [vGate_apply]
  simp only [Matrix.pauliX, Matrix.pauliY, Matrix.pauliZ, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, F2.sum_univ_two, of_apply, diagonal_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 + 1 : F2) = 0 from rfl, show (0 : F2) ≠ 1 by decide, omega_eq,
      omegaBar_eq]
  ring

/-- **`(I + V)/2 = |M⟩⟨M|`**: the outcome-`+1` projection of a measurement of `V` prepares `|M⟩`
(Trivedi, NAT3045 (2026), Part 3, §2.3). -/
theorem half_one_add_vGate : (2 : ℂ)⁻¹ • (1 + vGate) = vecMulVec magicM (star magicM) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ :=
    Complex.invSqrtTwo_mul_self
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, vGate_apply, Matrix.one_apply, vecMulVec,
    of_apply, Pi.star_apply, magicM, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, map_pow, conj_omega]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [one_ne_zero, zero_ne_one, ↓reduceIte, and_self, and_false, and_true, zero_add,
      add_zero, ZMod.val_zero, show (1 : F2).val = 1 from rfl, pow_zero, pow_one, mul_one]
  · rw [h2]
  · rw [← mul_assoc, h2]
  · rw [mul_right_comm, h2]
  · linear_combination (-omega * omegaBar) * h2 - 2⁻¹ * omega_mul_omegaBar

end Magic

end FT
