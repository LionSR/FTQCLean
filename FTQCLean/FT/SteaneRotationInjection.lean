/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SteaneRotationForm
import FTQCLean.FT.PauliProductInjection

/-!
# The 7-to-1 protocol: absorbed rotations and π/4 injections

Litinski (arXiv:1808.02892v3, §3.2 and Appendix D) turns the 7-to-1 `|Y⟩` distillation protocol
into rotations on four qubits (`TriorthogonalRotations.m7_rotation_form`). Three of the seven
rotations are single-qubit rotations `(Z_i)_{π/4}` about the stabilizer rows; acting on the
initial `|+⟩` they turn it into `e^{−iπ/4}|Y⟩` and are absorbed into the inputs. The remaining
four are rotations `(Z(M_{·j}))_{π/4}` about weight-three products; each is performed by the
selective π/4 rotation of §3.4, Fig. 12 (`PauliProductInjection.selective_piFour_X`), which
consumes an ancilla in `|0⟩` and leaves the rotation up to a Pauli correction.

## Main definitions

* `prodKet φ`: the product state `⊗_a φ_a` on a register of qubits.
* `yKet`: `|Y⟩ = (|0⟩ + i|1⟩)/√2`.

## Main statements

* `rot_pi_div_four_mulVec_xKet_zero`: `Z_{π/4}|+⟩ = e^{−iπ/4}|Y⟩`.
* `m7_rotation_form_absorbed`, `m7_rotation_form_yKet`: the transversal π/4 rotation applied to
  the encoded `|+⟩^{⊗4}` equals the encoding of the four weight-three rotations applied to
  `|Y⟩|Y⟩|Y⟩|+⟩`, with the global phase `e^{−3iπ/4}`.
* `selective_piFour_X_corrected`: after the Pauli correction `P^{a+b+1}` the selective π/4
  rotation leaves `P_{π/4}|ψ⟩` in every branch.
* `m7_rotation_injection`: the same for the four rotations of the 7-to-1 protocol.
-/

open Matrix Pauli PauliRotationCalculus OperatorQEC Kronecker

namespace TriorthogonalRotations

local notation "σX" => Universality.pauliX
local notation "σY" => Universality.pauliY
local notation "σZ" => Universality.pauliZ

section Diagonal

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- The product state `⊗_a φ_a` on the register `ρ → F2` (Nielsen--Chuang §2.2.8). -/
def prodKet (φ : ρ → F2 → ℂ) : (ρ → F2) → ℂ :=
  fun x ↦ ∏ a, φ a (x a)

/-- A rotation about a `Z`-type product is diagonal (Litinski, arXiv:1808.02892v3, §3.1):
`(Z(c))_θ = diag(cos θ − i sin θ (−1)^{c·s})`. -/
theorem rot_ofZ_eq_diagonal (θ : ℝ) (c : ρ → F2) :
    rot θ (toMatrix (GenPauli.ofZ c : Pauli ρ)) = diagonal fun s ↦
      (Real.cos θ : ℂ) - Complex.I * Real.sin θ * (-1 : ℂ) ^ (c ⬝ᵥ s).val := by
  ext t s
  simp only [rot, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, toMatrix_ofZ_apply,
    diagonal_apply, smul_eq_mul]
  split_ifs with h
  · subst h; ring
  · simp

/-- A `Z`-type Pauli product is an involution (Gottesman, arXiv:quant-ph/9705052, §2.2). -/
theorem toMatrix_ofZ_mul_self (c : ρ → F2) :
    toMatrix (GenPauli.ofZ c : Pauli ρ) * toMatrix (GenPauli.ofZ c : Pauli ρ) = 1 := by
  have hd : toMatrix (GenPauli.ofZ c : Pauli ρ) = diagonal fun s ↦ (-1 : ℂ) ^ (c ⬝ᵥ s).val := by
    ext t s
    rw [toMatrix_ofZ_apply, diagonal_apply]
    split_ifs with h <;> simp [h]
  rw [hd, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext s
  rw [← pow_add, ← two_mul, pow_mul]
  simp

/-- A product of diagonal matrices along a list is the diagonal of the products of the
entries. -/
theorem list_prod_map_diagonal {κ : Type} (l : List κ) (d : κ → (ρ → F2) → ℂ) :
    (l.map fun j ↦ diagonal (d j)).prod = diagonal fun s ↦ (l.map fun j ↦ d j s).prod := by
  induction l with
  | nil => simp [diagonal_one]
  | cons j l ih => simp [List.prod_cons, ih, diagonal_mul_diagonal]

end Diagonal

/-! ### Absorbing the single-qubit rotations -/

/-- The `Y` eigenstate `|Y⟩ = (|0⟩ + i|1⟩)/√2`, the output of the 7-to-1 protocol (Litinski,
arXiv:1808.02892v3, Appendix D). -/
noncomputable def yKet : F2 → ℂ :=
  fun c ↦ ((√2 / 2 : ℝ) : ℂ) * Complex.I ^ c.val

/-- **Absorbing a single-qubit π/4 rotation into the initial state** (Litinski,
arXiv:1808.02892v3, §3.2): `Z_{π/4}|+⟩ = e^{−iπ/4}|Y⟩`. -/
theorem rot_pi_div_four_mulVec_xKet_zero :
    rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0 =
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) • yKet := by
  have he : Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
      ((√2 / 2 : ℝ) : ℂ) - ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast; ring
  ext c
  rw [PauliProductInjection.rot_mulVec_apply, PauliProductInjection.pauliZ_mulVec,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Pi.smul_apply, smul_eq_mul, he]
  simp only [PauliProductInjection.xKet, yKet, ZMod.val_zero, zero_mul, pow_zero, mul_one]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, mul_one]
    ring
  · simp only [show (1 : F2).val = 1 from rfl, pow_one]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The four multi-qubit columns of `M_{7-to-1}`, in the order of the circuit. -/
def m7Rotations : List (Fin 7) := [3, 4, 5, 6]

/-- **The 7-to-1 protocol after absorbing the single-qubit rotations** (Litinski,
arXiv:1808.02892v3, §3.2 and Appendix D). The transversal π/4 rotation on seven qubits applied
to the encoded `|+⟩^{⊗4}` equals the encoding of the four rotations `(Z(M_{·j}))_{π/4}`,
`j = 3, …, 6`, applied to `Z_{π/4}|+⟩ ⊗ Z_{π/4}|+⟩ ⊗ Z_{π/4}|+⟩ ⊗ |+⟩`: the three unit columns
(`m7_unit_columns`) act on the stabilizer rows `2, 1, 0` of the initial state. -/
theorem m7_rotation_form_absorbed :
    ((List.finRange 7).map fun j ↦ rot (Real.pi / 4) (toMatrix (Z j))).prod *ᵥ
        (encodeMat m7 *ᵥ prodKet fun _ ↦ PauliProductInjection.xKet 0) =
      encodeMat m7 *ᵥ ((m7Rotations.map fun j ↦
        rot (Real.pi / 4) (toMatrix (GenPauli.ofZ (fun a ↦ m7 a j) : Pauli (Fin 4)))).prod *ᵥ
        prodKet ![rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0,
          rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0,
          rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0,
          PauliProductInjection.xKet 0]) := by
  rw [mulVec_mulVec, m7_rotation_form, ← mulVec_mulVec]
  refine congrArg (encodeMat m7 *ᵥ ·) ?_
  simp only [rot_ofZ_eq_diagonal, list_prod_map_diagonal]
  funext x
  rw [mulVec_diagonal, mulVec_diagonal, ← Fin.prod_univ_def, Fin.prod_univ_seven]
  have hv : prodKet ![rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0,
      rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0,
      rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0, PauliProductInjection.xKet 0] x =
      (rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0) (x 0) *
        (rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0) (x 1) *
        (rot (Real.pi / 4) σZ *ᵥ PauliProductInjection.xKet 0) (x 2) *
        PauliProductInjection.xKet 0 (x 3) := by
    simp [prodKet, Fin.prod_univ_four]
  rw [hv]
  simp only [prodKet, Fin.prod_univ_four, m7Rotations, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, PauliProductInjection.rot_mulVec_apply,
    PauliProductInjection.pauliZ_mulVec]
  have h0 : (fun a ↦ m7 a 0) ⬝ᵥ x = x 2 := by simp [m7, dotProduct, Fin.sum_univ_four]
  have h1 : (fun a ↦ m7 a 1) ⬝ᵥ x = x 1 := by simp [m7, dotProduct, Fin.sum_univ_four]
  have h2 : (fun a ↦ m7 a 2) ⬝ᵥ x = x 0 := by simp [m7, dotProduct, Fin.sum_univ_four]
  rw [h0, h1, h2]
  ring

/-- **The 7-to-1 protocol on `|Y⟩` inputs** (Litinski, arXiv:1808.02892v3, §3.2 and
Appendix D): the absorbed rotations turn three of the inputs into `|Y⟩`, up to the global phase
`e^{−3iπ/4}`. -/
theorem m7_rotation_form_yKet :
    ((List.finRange 7).map fun j ↦ rot (Real.pi / 4) (toMatrix (Z j))).prod *ᵥ
        (encodeMat m7 *ᵥ prodKet fun _ ↦ PauliProductInjection.xKet 0) =
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ^ 3 •
        encodeMat m7 *ᵥ ((m7Rotations.map fun j ↦
          rot (Real.pi / 4) (toMatrix (GenPauli.ofZ (fun a ↦ m7 a j) : Pauli (Fin 4)))).prod *ᵥ
          prodKet ![yKet, yKet, yKet, PauliProductInjection.xKet 0]) := by
  have hprod : prodKet ![Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) • yKet,
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) • yKet,
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) • yKet,
      PauliProductInjection.xKet 0] =
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ^ 3 •
        prodKet ![yKet, yKet, yKet, PauliProductInjection.xKet 0] := by
    funext x
    simp only [prodKet, Fin.prod_univ_four, Pi.smul_apply, smul_eq_mul]
    simp
    ring
  rw [m7_rotation_form_absorbed, rot_pi_div_four_mulVec_xKet_zero, hprod, mulVec_smul,
    mulVec_smul]

/-! ### The four rotations by selective π/4 injection -/

section Injection

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Scalars pull out of the data factor of a product vector. -/
theorem tensorVec_smul_left (c : ℂ) (ψ : n → ℂ) (φ : F2 → ℂ) :
    tensorVec (c • ψ) φ = c • tensorVec ψ φ := by
  ext ⟨i, d⟩
  simp [tensorVec, mul_assoc]

/-- `P P_{−π/4} = i P_{π/4}` for an involution `P` (Litinski, arXiv:1808.02892v3, §2: π/2
rotations are Pauli operators). -/
theorem mul_rot_neg_pi_div_four {P : Matrix n n ℂ} (hP : P * P = 1) :
    P * rot (-(Real.pi / 4)) P = Complex.I • rot (Real.pi / 4) P := by
  simp only [rot, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hP, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_sub, smul_smul]
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  rw [show Complex.I * (Complex.I * ((√2 / 2 : ℝ) : ℂ)) = -((√2 / 2 : ℝ) : ℂ) by
    rw [← mul_assoc, h]; ring]
  push_cast
  module

/-- **The selective π/4 rotation after its Pauli correction** (Litinski, arXiv:1808.02892v3,
§3.4, Fig. 12): with an ancilla in `|0⟩`, measuring `P ⊗ Y` (outcome `a`), then the ancilla in
the `X` basis (outcome `b`), then applying `P^{a+b+1}` to the data, leaves
`P_{π/4}|ψ⟩ ⊗ |b_X⟩` up to the unit scalar `i(−i)^{a+b}/2`, in every branch. -/
theorem selective_piFour_X_corrected (P : Matrix n n ℂ) (hP : P * P = 1) (ψ : n → ℂ)
    (a b : F2) :
    ((P ^ (a + b + 1).val) ⊗ₖ (1 : Matrix F2 F2 ℂ)) *ᵥ
        (PauliProductInjection.eigProj (1 ⊗ₖ σX) b *ᵥ
          (PauliProductInjection.eigProj (P ⊗ₖ σY) a *ᵥ tensorVec ψ (Pi.single 0 1))) =
      (Complex.I * (-Complex.I) ^ (a + b).val / 2) •
        tensorVec (rot (Real.pi / 4) P *ᵥ ψ) (PauliProductInjection.xKet b) := by
  rw [PauliProductInjection.selective_piFour_X P hP ψ a b, mulVec_smul,
    PauliProductInjection.kronecker_mulVec_tensorVec, one_mulVec, mulVec_mulVec]
  have hk : P ^ (a + b + 1).val * (P ^ (a + b).val * rot (-(Real.pi / 4)) P) =
      Complex.I • rot (Real.pi / 4) P := by
    rw [← mul_rot_neg_pi_div_four hP]
    generalize a + b = e
    rcases F2.eq_zero_or_eq_one e with rfl | rfl
    · simp [show (1 : F2).val = 1 from rfl]
    · simp [show (1 + 1 : F2) = 0 from rfl, show (1 : F2).val = 1 from rfl]
  rw [hk, smul_mulVec, tensorVec_smul_left, smul_smul]
  congr 1
  ring

end Injection

/-- **The four rotations of the 7-to-1 protocol by selective π/4 injection** (Litinski,
arXiv:1808.02892v3, §3.2, §3.4 Fig. 12 and Appendix D): for each column `j` of `M_{7-to-1}`,
the corrected selective π/4 rotation with `P = Z(M_{·j})` performs the rotation
`(Z(M_{·j}))_{π/4}` of `m7_rotation_form_yKet` in every branch. -/
theorem m7_rotation_injection (j : Fin 7) (ψ : (Fin 4 → F2) → ℂ) (a b : F2) :
    ((toMatrix (GenPauli.ofZ (fun i ↦ m7 i j) : Pauli (Fin 4)) ^ (a + b + 1).val) ⊗ₖ
          (1 : Matrix F2 F2 ℂ)) *ᵥ
        (PauliProductInjection.eigProj (1 ⊗ₖ σX) b *ᵥ
          (PauliProductInjection.eigProj
            (toMatrix (GenPauli.ofZ (fun i ↦ m7 i j) : Pauli (Fin 4)) ⊗ₖ σY) a *ᵥ
            tensorVec ψ (Pi.single 0 1))) =
      (Complex.I * (-Complex.I) ^ (a + b).val / 2) •
        tensorVec (rot (Real.pi / 4) (toMatrix (GenPauli.ofZ (fun i ↦ m7 i j) : Pauli (Fin 4)))
          *ᵥ ψ) (PauliProductInjection.xKet b) :=
  selective_piFour_X_corrected _ (toMatrix_ofZ_mul_self _) ψ a b

end TriorthogonalRotations
