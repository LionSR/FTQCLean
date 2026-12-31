/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PauliRotationCalculus
import FTQCLean.Quantum.Code.OperatorQEC

/-!
# Consuming magic states for Pauli product rotations

In Litinski's scheme every non-Clifford gate is a π/8 Pauli product rotation
`P_{π/8} = exp(−iπP/8)`, performed by consuming a magic state
`|m⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`: one measures the Pauli product `P ⊗ Z` on the data qubits and
the magic-state qubit, then measures the magic-state qubit in the `X` basis. The data qubits are
left in `P_{π/8}|ψ⟩` up to a Pauli correction `P` (for the `X` outcome) and a Clifford
correction `P_{π/4}` (for the `P ⊗ Z` outcome). Each of the four outcomes has probability `1/4`.
Similarly, with an ancilla in `|0⟩`, measuring `P ⊗ Y` and then the ancilla in the `X` or `Z`
basis performs a π/4 rotation or the identity, up to a Pauli correction: the selective π/4
rotation.

All statements here are for an arbitrary operator `P` on an arbitrary finite register with
`P² = 1` (and `Pᴴ = P` for the probabilities); a Hermitian Pauli product is the case of
interest. The ancilla is a qubit indexed by `F2`, and the joint register is `n × F2`; product
vectors are `Matrix.kronVec`. A measurement of an involution `M` with outcome `(−1)^a`
applies the projector `(1 + (−1)^a M)/2` (`eigProj`).

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3, §2,
Fig. 3 (π/8 rotations by consumption of `|m⟩`), §3.4, Fig. 12 (auto-corrected π/8 rotation and
the selective π/4 rotation with `|0⟩` and a `P ⊗ Y` measurement), §5 (post-corrected π/8
rotations). The rotation convention is
Litinski's, `P_φ = exp(−iφP) = PauliRotationCalculus.rot φ P`.

## Main definitions

* `PauliProductInjection.eigProj M a`: the projector `(1 + (−1)^a M)/2`.
* `PauliProductInjection.magicKet`: `|m⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`.
* `PauliProductInjection.xKet b`: `|±⟩ = (|0⟩ + (−1)^b|1⟩)/√2`.

## Main statements

* `piEight_injection`: measuring `P ⊗ Z` (outcome `a`) and `X` on the ancilla (outcome `b`)
  maps `|ψ⟩|m⟩` to `((−1)^{ab} e^{iπ/8}/2) · P^b (P_{−π/4})^a P_{π/8}|ψ⟩ ⊗ |b_X⟩`.
* `piEight_injection_corrected`: after the correction `(P_{π/4})^a P^b` the data are in
  `P_{π/8}|ψ⟩` in every branch.
* `piEight_injection_prob`: each of the four branches has probability `1/4`.
* `selective_piFour_X`, `selective_piFour_Z`, `selective_piFour_X_prob`,
  `selective_piFour_Z_prob`: the selective π/4 rotation.
* `correctedBranch_Z`, `correctedBranch_X`: consuming the two-qubit resource state `|m⟩|0⟩`
  with the measurements `P ⊗ Z ⊗ 1`, `1 ⊗ Z ⊗ Y`, the correction qubit in `Z` or `X`, and the
  magic state in `X` performs `P^j P_{±π/8}`, the sign chosen by the basis of the correction
  qubit: the post-corrected π/8 rotation (Litinski, §5).
* `autoCorrected_eq`: choosing that basis by the outcome of `P ⊗ Z` gives `P^j P_{π/8}` in every
  branch: the auto-corrected π/8 rotation (Litinski, §3.4, Fig. 12b).
-/

open Matrix OperatorQEC Kronecker

namespace PauliProductInjection

open PauliRotationCalculus

/-- The one-qubit Pauli matrices of `FTQCLean.FT.Universality`. -/
local notation "σX" => Universality.pauliX
local notation "σY" => Universality.pauliY
local notation "σZ" => Universality.pauliZ

/-! ### Product vectors -/

section Tensor

variable {n : Type} [Fintype n]

theorem kronecker_mulVec_tensorVec (A : Matrix n n ℂ) (B : Matrix F2 F2 ℂ) (ψ : n → ℂ)
    (φ : F2 → ℂ) : (A ⊗ₖ B) *ᵥ Matrix.kronVec ψ φ = Matrix.kronVec (A *ᵥ ψ) (B *ᵥ φ) := by
  ext ⟨i, c⟩
  simp only [mulVec, dotProduct, Matrix.kronVec, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype n] in
theorem tensorVec_apply (ψ : n → ℂ) (φ : F2 → ℂ) (i : n) (c : F2) :
    Matrix.kronVec ψ φ (i, c) = ψ i * φ c := rfl

end Tensor

/-! ### Projectors and one-qubit states -/

/-- The projector `(1 + (−1)^a M)/2` onto the `(−1)^a` eigenspace of an involution `M`: the
operator applied to the state when the measurement of `M` has outcome `(−1)^a`. For a
Hermitian Pauli `M` on `ι → F2` it is `Pauli.measProj`. -/
noncomputable def eigProj {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) (a : F2) :
    Matrix m m ℂ :=
  (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ a.val) • M)

/-- The magic state `|m⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` (Litinski, arXiv:1808.02892v3, §2). -/
noncomputable def magicKet : F2 → ℂ :=
  fun c ↦ ((√2 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) ^ c.val

/-- The `X` eigenstate `(|0⟩ + (−1)^b|1⟩)/√2`. -/
noncomputable def xKet (b : F2) : F2 → ℂ :=
  fun c ↦ ((√2 / 2 : ℝ) : ℂ) * (-1 : ℂ) ^ (b.val * c.val)

theorem pauliZ_mulVec (v : F2 → ℂ) (c : F2) : (σZ *ᵥ v) c = (-1 : ℂ) ^ c.val * v c := by
  simp [Universality.pauliZ, mulVec_diagonal]

theorem pauliX_mulVec (v : F2 → ℂ) (c : F2) : (σX *ᵥ v) c = v (c + 1) := by
  simp only [mulVec, dotProduct, Universality.pauliX, of_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp [(F2.add_self 1)]

theorem pauliY_mulVec (v : F2 → ℂ) (c : F2) :
    (σY *ᵥ v) c = Complex.I * (-1 : ℂ) ^ (c + 1).val * v (c + 1) := by
  simp only [mulVec, dotProduct, Universality.pauliY, of_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp [(F2.add_self 1), (ZMod.val_one 2)]

/-- A measurement of `A ⊗ B` on a product vector. -/
theorem eigProj_kronecker_mulVec {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (B : Matrix F2 F2 ℂ) (a : F2) (v : n × F2 → ℂ) :
    eigProj (A ⊗ₖ B) a *ᵥ v = (1 / 2 : ℂ) • (v + ((-1 : ℂ) ^ a.val) • ((A ⊗ₖ B) *ᵥ v)) := by
  rw [eigProj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec]

/-! ### The rotation in exponential form -/

section Rot

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Euler's formula for the cosine, with the inverse of the phase. -/
theorem ofReal_cos_eq (x : ℝ) :
    ((Real.cos x : ℝ) : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) + (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, neg_mul]

/-- Euler's formula for the sine, with the inverse of the phase. -/
theorem I_mul_ofReal_sin_eq (x : ℝ) :
    Complex.I * ((Real.sin x : ℝ) : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) - (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_sin, Complex.sin, ← Complex.exp_neg, neg_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem rot_mulVec_apply (φ : ℝ) (P : Matrix n n ℂ) (ψ : n → ℂ) (i : n) :
    (rot φ P *ᵥ ψ) i = (Real.cos φ : ℂ) * ψ i - Complex.I * Real.sin φ * (P *ᵥ ψ) i := by
  simp [rot, sub_mulVec, smul_mulVec]

end Rot

/-! ### π/8 rotations by consumption of `|m⟩` -/

section Injection

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem zeta_ne_zero :
    Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _

private theorem exp_pi_div_four_eq :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) ^ 2 := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem rot_neg_pi_div_four_mul_rot {P : Matrix n n ℂ} (hP : P * P = 1) :
    rot (-(Real.pi / 4)) P * rot (Real.pi / 8) P = rot (-(Real.pi / 8)) P := by
  rw [rot_mul_rot hP]
  congr 1
  ring

/-- **π/8 Pauli product rotation by consumption of a magic state** (Litinski,
arXiv:1808.02892v3, §2, Fig. 3). For an involution `P` (a Hermitian Pauli product), measuring
`P ⊗ Z` on `|ψ⟩ ⊗ |m⟩` with outcome `(−1)^a`, then `X` on the ancilla with outcome `(−1)^b`,
leaves `P^b (P_{−π/4})^a P_{π/8}|ψ⟩ ⊗ |b_X⟩` times `(−1)^{ab} e^{iπ/8}/2`. So the π/8 rotation
is performed up to the Pauli correction `P` (outcome `b = 1`) and the Clifford correction
`P_{π/4}` (outcome `a = 1`). -/
theorem piEight_injection (P : Matrix n n ℂ) (hP : P * P = 1) (ψ : n → ℂ) (a b : F2) :
    eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ Matrix.kronVec ψ magicKet) =
      ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2) •
        Matrix.kronVec ((P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) *ᵥ ψ)
          (xKet b) := by
  have hPP : ∀ v : n → ℂ, P *ᵥ (P *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, hP, one_mulVec]
  set ζ := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) with hζ
  have hζ0 : ζ ≠ 0 := zeta_ne_zero
  have hR1 : ∀ φ : ℝ, ∀ i, (P *ᵥ (rot φ P *ᵥ ψ)) i =
      (Real.cos φ : ℂ) * (P *ᵥ ψ) i - Complex.I * Real.sin φ * ψ i := by
    intro φ i
    simp only [rot, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, hPP,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcos8 := ofReal_cos_eq (Real.pi / 8)
  have hsin8 := I_mul_ofReal_sin_eq (Real.pi / 8)
  have hcosn := ofReal_cos_eq (-(Real.pi / 8))
  have hsinn := I_mul_ofReal_sin_eq (-(Real.pi / 8))
  have hneg : Complex.exp (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) = ζ⁻¹ := by
    rw [hζ, ← Complex.exp_neg]; congr 1; push_cast; ring
  rw [hneg, inv_inv] at hcosn hsinn
  rw [← hζ] at hcos8 hsin8
  have hstep : (P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) =
      P ^ b.val * rot (if a = 0 then Real.pi / 8 else -(Real.pi / 8)) P := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · simp
    · simp only [(ZMod.val_one 2), pow_one, mul_assoc, rot_neg_pi_div_four_mul_rot hP]
      simp
  rw [hstep, eigProj_kronecker_mulVec P σZ a, kronecker_mulVec_tensorVec,
    eigProj_kronecker_mulVec, mulVec_smul, mulVec_add, mulVec_smul, kronecker_mulVec_tensorVec,
    kronecker_mulVec_tensorVec, one_mulVec, one_mulVec]
  ext ⟨i, c⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, pauliX_mulVec, pauliZ_mulVec,
    smul_eq_mul, magicKet, xKet, exp_pi_div_four_eq, ← hζ]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp only [(ZMod.val_one 2), (F2.add_self 1), zero_add, ZMod.val_zero, ↓reduceIte,
      show (1 : F2) ≠ 0 from by decide, pow_zero, pow_one, one_mul, mul_one, mul_zero,
      ← mulVec_mulVec, hR1, rot_mulVec_apply, hcos8, hsin8, hcosn, hsinn] <;>
    field_simp <;> ring

/-- **Corrected π/8 injection** (Litinski, arXiv:1808.02892v3, §2, Fig. 3): after the Pauli
correction `P^b` and the Clifford correction `(P_{π/4})^a`, every branch of the magic-state
consumption leaves the data in `P_{π/8}|ψ⟩`. -/
theorem piEight_injection_corrected (P : Matrix n n ℂ) (hP : P * P = 1) (ψ : n → ℂ)
    (a b : F2) :
    ((rot (Real.pi / 4) P ^ a.val * P ^ b.val) ⊗ₖ (1 : Matrix F2 F2 ℂ)) *ᵥ
        (eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ Matrix.kronVec ψ magicKet)) =
      ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2) •
        Matrix.kronVec (rot (Real.pi / 8) P *ᵥ ψ) (xKet b) := by
  rw [piEight_injection P hP, mulVec_smul, kronecker_mulVec_tensorVec, one_mulVec,
    mulVec_mulVec]
  congr 3
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [(ZMod.val_one 2), ZMod.val_zero, pow_zero, pow_one, one_mul, mul_one, ← mul_assoc]
  · rw [hP, one_mul]
  · rw [rot_mul_rot hP, add_neg_cancel, rot_zero, one_mul]
  · rw [mul_assoc (rot _ P) P P, hP, mul_one, rot_mul_rot hP, add_neg_cancel, rot_zero, one_mul]

/-! ### Probabilities -/

omit [DecidableEq n] in
theorem star_tensorVec_dotProduct (ψ : n → ℂ) (φ : F2 → ℂ) :
    star (Matrix.kronVec ψ φ) ⬝ᵥ Matrix.kronVec ψ φ = (star ψ ⬝ᵥ ψ) * (star φ ⬝ᵥ φ) := by
  simp only [dotProduct, Matrix.kronVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem half_sqrt_two_sq : ((√2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
  push_cast; ring

theorem star_xKet_dotProduct (b : F2) : star (xKet b) ⬝ᵥ xKet b = 1 := by
  simp only [dotProduct, xKet, F2.sum_eq, Pi.star_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [(ZMod.val_one 2), ZMod.val_zero, zero_mul, mul_one, pow_zero, pow_one, map_one,
      map_neg,
      mul_neg, neg_mul, neg_neg, one_mul] <;>
    linear_combination 2 * half_sqrt_two_sq

/-- `P_φ` is unitary when `P` is a Hermitian involution. -/
theorem star_rot_mulVec_dotProduct {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (φ : ℝ) (ψ : n → ℂ) :
    star (rot φ P *ᵥ ψ) ⬝ᵥ (rot φ P *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  have hstar : (rot φ P)ᴴ = rot (-φ) P := by
    simp only [rot, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hPh, Real.sin_neg,
      Real.cos_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_mul, mul_neg]
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hstar, rot_neg_mul_rot hP, vecMul_one]

/-- The involution `P` preserves the norm when it is Hermitian. -/
theorem star_mulVec_dotProduct_self {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hPh, hP, vecMul_one]

private theorem star_unit_mul_self {z : ℂ} (hz : star z * z = 1) (c : ℂ) :
    star (z / 2) * (z / 2 * c) = 1 / 4 * c := by
  rw [star_div₀, show star (2 : ℂ) = 2 from by simp]
  linear_combination (c / 4) * hz

/-- **Each branch of the π/8 injection has probability `1/4`** (Litinski, arXiv:1808.02892v3,
§2, Fig. 3): for a Hermitian involution `P`, the squared norm of every post-measurement vector
is a quarter of that of `|ψ⟩`. -/
theorem piEight_injection_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) (a b : F2) :
    let v := eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ Matrix.kronVec ψ magicKet)
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := piEight_injection P hP ψ a b
  have hM : star ((P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) *ᵥ ψ) ⬝ᵥ
      ((P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) *ᵥ ψ) =
        star ψ ⬝ᵥ ψ := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
      <;>
      simp only [(ZMod.val_one 2), ZMod.val_zero, pow_zero, pow_one, one_mul, mul_one,
        ← mulVec_mulVec,
        star_rot_mulVec_dotProduct hP hPh, star_mulVec_dotProduct_self hP hPh]
  have hz : star ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I))
      * ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [star_mul', show ∀ x y u w : ℂ, x * y * (u * w) = (x * u) * (y * w) from
      fun _ _ _ _ ↦ by ring, Complex.star_neg_one_pow_mul_self, Complex.star_def,
        ← Complex.exp_conj,
      ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel,
      Complex.exp_zero, one_mul]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_tensorVec_dotProduct,
    star_xKet_dotProduct, mul_one, smul_eq_mul, smul_eq_mul, hM, star_unit_mul_self hz]

/-! ### The selective π/4 rotation -/

/-- **Selective π/4 rotation, `X` branch** (Litinski, arXiv:1808.02892v3, §3.4, Fig. 12): with
an ancilla in `|0⟩`, measuring `P ⊗ Y` (outcome `a`) and then `X` on the ancilla (outcome `b`)
leaves `(−i)^{a+b} P^{a+b} P_{−π/4}|ψ⟩ ⊗ |b_X⟩ / 2`: a π/4 rotation up to the Pauli
correction `P`. -/
theorem selective_piFour_X (P : Matrix n n ℂ) (hP : P * P = 1) (ψ : n → ℂ) (a b : F2) :
    eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ Matrix.kronVec ψ (Pi.single 0 1)) =
      ((-Complex.I) ^ (a + b).val / 2) •
        Matrix.kronVec ((P ^ (a + b).val * rot (-(Real.pi / 4)) P) *ᵥ ψ) (xKet b) := by
  have hPP : ∀ v : n → ℂ, P *ᵥ (P *ᵥ v) = v := fun v ↦ by
    rw [mulVec_mulVec, hP, one_mulVec]
  have hR1 : ∀ φ : ℝ, ∀ i, (P *ᵥ (rot φ P *ᵥ ψ)) i =
      (Real.cos φ : ℂ) * (P *ᵥ ψ) i - Complex.I * Real.sin φ * ψ i := by
    intro φ i
    simp only [rot, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, hPP,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hc : ((Real.cos (-(Real.pi / 4)) : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by
    rw [Real.cos_neg, Real.cos_pi_div_four]
  have hs : ((Real.sin (-(Real.pi / 4)) : ℝ) : ℂ) = -((√2 / 2 : ℝ) : ℂ) := by
    rw [Real.sin_neg, Real.sin_pi_div_four, Complex.ofReal_neg]
  rw [eigProj_kronecker_mulVec P σY a, kronecker_mulVec_tensorVec,
    eigProj_kronecker_mulVec, mulVec_smul, mulVec_add, mulVec_smul, kronecker_mulVec_tensorVec,
    kronecker_mulVec_tensorVec, one_mulVec, one_mulVec]
  ext ⟨i, c⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, pauliX_mulVec, pauliY_mulVec,
    smul_eq_mul, xKet]
  generalize hr : ((√2 / 2 : ℝ) : ℂ) = r at hc hs
  have hr2 : r ^ 2 = 1 / 2 := by rw [← hr, half_sqrt_two_sq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp only [(ZMod.val_one 2), (F2.add_self 1), zero_add, add_zero, ZMod.val_zero, pow_zero,
      pow_one,
      one_mul, mul_one, mul_zero, ← mulVec_mulVec, rot_mulVec_apply, hR1, hc, hs,
      Pi.single_apply, show (1 : F2) ≠ 0 from by decide, ↓reduceIte] <;>
    ring_nf <;> simp only [hr2, Complex.I_sq] <;> ring

/-- **Selective π/4 rotation, `Z` branch** (Litinski, arXiv:1808.02892v3, §3.4, Fig. 12):
measuring the ancilla in the `Z` basis instead (outcome `c`) leaves `P^c|ψ⟩ ⊗ |c⟩` times
`(i(−1)^a)^c/2`: the identity up to the Pauli correction `P`. -/
theorem selective_piFour_Z (P : Matrix n n ℂ) (ψ : n → ℂ) (a c : F2) :
    eigProj (1 ⊗ₖ σZ) c *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ Matrix.kronVec ψ (Pi.single 0 1)) =
      ((Complex.I * (-1 : ℂ) ^ a.val) ^ c.val / 2) •
        Matrix.kronVec ((P ^ c.val) *ᵥ ψ) (Pi.single c 1) := by
  rw [eigProj_kronecker_mulVec P σY a, kronecker_mulVec_tensorVec,
    eigProj_kronecker_mulVec, mulVec_smul, mulVec_add, mulVec_smul, kronecker_mulVec_tensorVec,
    kronecker_mulVec_tensorVec, one_mulVec, one_mulVec]
  ext ⟨i, d⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, pauliZ_mulVec, pauliY_mulVec,
    smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp only [(ZMod.val_one 2), (F2.add_self 1), zero_add, add_zero, ZMod.val_zero, pow_zero,
      pow_one,
      one_mul, mul_one, mul_zero, Pi.single_apply, show (1 : F2) ≠ 0 from by decide,
      show (0 : F2) ≠ 1 from by decide, ↓reduceIte, one_mulVec] <;>
    ring

/-- Each branch of the selective π/4 rotation (`X` measurement) has probability `1/4`. -/
theorem selective_piFour_X_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) (a b : F2) :
    let v := eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ Matrix.kronVec ψ (Pi.single 0 1))
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := selective_piFour_X P hP ψ a b
  have hM : star ((P ^ (a + b).val * rot (-(Real.pi / 4)) P) *ᵥ ψ) ⬝ᵥ
      ((P ^ (a + b).val * rot (-(Real.pi / 4)) P) *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rcases F2.eq_zero_or_eq_one (a + b) with h | h <;> rw [h] <;>
      simp only [(ZMod.val_one 2), ZMod.val_zero, pow_zero, pow_one, one_mul, ← mulVec_mulVec,
        star_rot_mulVec_dotProduct hP hPh, star_mulVec_dotProduct_self hP hPh]
  have hz : star ((-Complex.I) ^ (a + b).val) * (-Complex.I) ^ (a + b).val = 1 := by
    rw [star_pow, ← mul_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, mul_neg,
      Complex.I_mul_I, neg_neg, one_pow]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_tensorVec_dotProduct,
    star_xKet_dotProduct, mul_one, smul_eq_mul, smul_eq_mul, hM, star_unit_mul_self hz]

/-- Each branch of the selective π/4 rotation (`Z` measurement) has probability `1/4`. -/
theorem selective_piFour_Z_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) (a c : F2) :
    let v := eigProj (1 ⊗ₖ σZ) c *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ Matrix.kronVec ψ (Pi.single 0 1))
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := selective_piFour_Z P ψ a c
  have hM : star ((P ^ c.val) *ᵥ ψ) ⬝ᵥ ((P ^ c.val) *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      simp only [(ZMod.val_one 2), ZMod.val_zero, pow_zero, pow_one, one_mulVec,
        star_mulVec_dotProduct_self hP hPh]
  have hsingle : star (Pi.single c (1 : ℂ)) ⬝ᵥ Pi.single c 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hz : star ((Complex.I * (-1 : ℂ) ^ a.val) ^ c.val) *
      (Complex.I * (-1 : ℂ) ^ a.val) ^ c.val = 1 := by
    rw [star_pow, ← mul_pow, star_mul', show star Complex.I * star ((-1 : ℂ) ^ a.val) *
        (Complex.I * (-1 : ℂ) ^ a.val) =
          (star Complex.I * Complex.I) * (star ((-1 : ℂ) ^ a.val) * (-1 : ℂ) ^ a.val) by ring,
      Complex.star_neg_one_pow_mul_self, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I,
        neg_neg,
      one_mul, one_pow]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_tensorVec_dotProduct, hsingle,
    mul_one, smul_eq_mul, smul_eq_mul, hM, star_unit_mul_self hz]

/-! ### Auto-corrected and post-corrected π/8 rotations -/

section Corrected

/-- A measurement of `A ⊗ 1` on a product vector measures `A` on the first factor. -/
theorem eigProj_kronecker_one_mulVec_tensorVec {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (a : F2) (v : m → ℂ) (φ : F2 → ℂ) :
    eigProj (A ⊗ₖ (1 : Matrix F2 F2 ℂ)) a *ᵥ Matrix.kronVec v φ
      = Matrix.kronVec (eigProj A a *ᵥ v) φ := by
  rw [eigProj_kronecker_mulVec, kronecker_mulVec_tensorVec, one_mulVec, eigProj, smul_mulVec,
    add_mulVec, one_mulVec, smul_mulVec]
  ext ⟨i, c⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, smul_eq_mul]
  ring

/-- On the range of the projector `(1 + (−1)^a M)/2` the involution `M` acts as `(−1)^a`. -/
theorem mul_eigProj {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ} (hM : M * M = 1)
    (a : F2) : M * eigProj M a = ((-1 : ℂ) ^ a.val) • eigProj M a := by
  have hs : ((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ a.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [eigProj, mul_smul_comm, mul_add, mul_one, hM, smul_add, smul_smul]
  rw [add_comm]
  match_scalars
  · ring
  · linear_combination (-1 / 2 : ℂ) * hs

/-- The projectors of measurements on different tensor factors commute. -/
theorem eigProj_one_kronecker_mul_kronecker_one {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix F2 F2 ℂ) (B : Matrix m m ℂ) (b : F2) :
    eigProj ((1 : Matrix m m ℂ) ⊗ₖ A) b * (B ⊗ₖ (1 : Matrix F2 F2 ℂ)) =
      (B ⊗ₖ (1 : Matrix F2 F2 ℂ)) * eigProj ((1 : Matrix m m ℂ) ⊗ₖ A) b := by
  simp only [eigProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    ← mul_kronecker_mul]

omit [Fintype n] [DecidableEq n] in
private theorem sub_kron (A B : Matrix n n ℂ) (C : Matrix F2 F2 ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext; simp [sub_mul]

omit [DecidableEq n] in
private theorem kron_one_mul_kron_one (A B : Matrix n n ℂ) :
    (A ⊗ₖ (1 : Matrix F2 F2 ℂ)) * (B ⊗ₖ (1 : Matrix F2 F2 ℂ)) = (A * B) ⊗ₖ 1 := by
  rw [← mul_kronecker_mul, one_mul]

private theorem one_kron_Z_eq (P : Matrix n n ℂ) (hP : P * P = 1) :
    (1 : Matrix n n ℂ) ⊗ₖ σZ = (P ⊗ₖ (1 : Matrix F2 F2 ℂ)) * (P ⊗ₖ σZ) := by
  rw [← mul_kronecker_mul, hP, one_mul]

private theorem commute_one_kron_Z (P : Matrix n n ℂ) :
    Commute ((1 : Matrix n n ℂ) ⊗ₖ σZ) (P ⊗ₖ (1 : Matrix F2 F2 ℂ)) := by
  change _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

/-- After the measurement of `P ⊗ Z` with outcome `(−1)^a`, the operator `Z` on the magic-state
qubit acts as `(−1)^a P` on the data. -/
private theorem one_kron_Z_mul_eigProj {P : Matrix n n ℂ} (hP : P * P = 1) (a : F2) :
    ((1 : Matrix n n ℂ) ⊗ₖ σZ) * eigProj (P ⊗ₖ σZ) a =
      ((-1 : ℂ) ^ a.val) • ((P ⊗ₖ (1 : Matrix F2 F2 ℂ)) * eigProj (P ⊗ₖ σZ) a) := by
  have hPZ : (P ⊗ₖ σZ) * (P ⊗ₖ σZ) = 1 := by
    rw [← mul_kronecker_mul, hP, Universality.pauliZ_mul_pauliZ, one_kronecker_one]
  rw [one_kron_Z_eq P hP, mul_assoc, mul_eigProj hPZ, mul_smul_comm]

private theorem one_kron_Z_pow_mul_eigProj {P : Matrix n n ℂ} (hP : P * P = 1) (a : F2)
    (k : ℕ) :
    ((1 : Matrix n n ℂ) ⊗ₖ σZ) ^ k * eigProj (P ⊗ₖ σZ) a =
      ((-1 : ℂ) ^ a.val) ^ k • (((P ^ k) ⊗ₖ (1 : Matrix F2 F2 ℂ)) * eigProj (P ⊗ₖ σZ) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, one_kron_Z_mul_eigProj hP, mul_smul_comm, ← mul_assoc,
      ((commute_one_kron_Z P).pow_left k).eq, mul_assoc, ih, mul_smul_comm, smul_smul,
      ← mul_assoc, kron_one_mul_kron_one, pow_succ' P k, pow_succ' ((-1 : ℂ) ^ a.val) k]

private theorem one_kron_Z_mul_self :
    ((1 : Matrix n n ℂ) ⊗ₖ σZ) * ((1 : Matrix n n ℂ) ⊗ₖ σZ) = 1 := by
  rw [← mul_kronecker_mul, one_mul, Universality.pauliZ_mul_pauliZ, one_kronecker_one]

private theorem commute_rot_pow (φ : ℝ) (P : Matrix n n ℂ) (k : ℕ) :
    Commute (rot φ P) (P ^ k) := by
  refine Commute.pow_right ?_ k
  exact ((Commute.one_left P).smul_left _).sub_left ((Commute.refl P).smul_left _)

private theorem rot_one_kron_Z_mul_eigProj {P : Matrix n n ℂ} (hP : P * P = 1) (a : F2) (φ : ℝ) :
    rot φ ((1 : Matrix n n ℂ) ⊗ₖ σZ) * eigProj (P ⊗ₖ σZ) a =
      (rot φ (((-1 : ℂ) ^ a.val) • P) ⊗ₖ (1 : Matrix F2 F2 ℂ)) * eigProj (P ⊗ₖ σZ) a := by
  rw [rot, sub_mul, smul_mul_assoc, smul_mul_assoc, one_kron_Z_mul_eigProj hP, one_mul, rot,
    sub_kron, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker,
    one_kronecker_one, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul,
    smul_smul]

/-- The resource state `|ψ⟩ ⊗ |m⟩ ⊗ |0⟩` of an auto-corrected or post-corrected π/8 rotation:
the data, the magic state, and the correction qubit (Litinski, arXiv:1808.02892v3, §3.4 and
§5). -/
noncomputable def resourceVec (ψ : n → ℂ) : (n × F2) × F2 → ℂ :=
  Matrix.kronVec (Matrix.kronVec ψ magicKet) (Pi.single 0 1)

/-- The vector after the measurements of `P ⊗ Z ⊗ 1` (outcome `a`) and of `1 ⊗ Z ⊗ Y`
(outcome `a'`), the measurement of the correction qubit by the operator `C` (outcome `e`), and
the measurement of the magic-state qubit in the `X` basis (outcome `b`). The measurements of the
two ancilla qubits act on different qubits and commute; the order is fixed here. -/
noncomputable def correctedBranch (P : Matrix n n ℂ) (C : Matrix F2 F2 ℂ) (a a' e b : F2)
    (ψ : n → ℂ) : (n × F2) × F2 → ℂ :=
  eigProj (((1 : Matrix n n ℂ) ⊗ₖ σX) ⊗ₖ (1 : Matrix F2 F2 ℂ)) b *ᵥ
    (eigProj ((1 : Matrix (n × F2) (n × F2) ℂ) ⊗ₖ C) e *ᵥ
      (eigProj (((1 : Matrix n n ℂ) ⊗ₖ σZ) ⊗ₖ σY) a' *ᵥ
        (eigProj ((P ⊗ₖ σZ) ⊗ₖ (1 : Matrix F2 F2 ℂ)) a *ᵥ resourceVec ψ)))

private theorem correctedBranch_of {P : Matrix n n ℂ} (hP : P * P = 1) (C : Matrix F2 F2 ℂ)
    (a a' e b : F2) (ψ : n → ℂ) (κ : ℂ) (B : Matrix n n ℂ) (φ : F2 → ℂ) (s : ℂ)
    (hsel : eigProj ((1 : Matrix (n × F2) (n × F2) ℂ) ⊗ₖ C) e *ᵥ
        (eigProj (((1 : Matrix n n ℂ) ⊗ₖ σZ) ⊗ₖ σY) a' *ᵥ
          Matrix.kronVec (eigProj (P ⊗ₖ σZ) a *ᵥ Matrix.kronVec ψ magicKet) (Pi.single 0 1)) =
        κ • Matrix.kronVec (s • ((B ⊗ₖ (1 : Matrix F2 F2 ℂ)) *ᵥ
          (eigProj (P ⊗ₖ σZ) a *ᵥ Matrix.kronVec ψ magicKet))) φ) :
    correctedBranch P C a a' e b ψ =
      (κ * s * ((-1 : ℂ) ^ (a.val * b.val) *
        Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2)) •
        Matrix.kronVec (Matrix.kronVec ((B * (P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val *
          rot (Real.pi / 8) P)) *ᵥ ψ) (xKet b)) φ := by
  rw [correctedBranch, resourceVec, eigProj_kronecker_one_mulVec_tensorVec, hsel, mulVec_smul,
    eigProj_kronecker_one_mulVec_tensorVec, mulVec_smul, mulVec_mulVec,
    eigProj_one_kronecker_mul_kronecker_one, ← mulVec_mulVec, piEight_injection P hP,
    mulVec_smul, kronecker_mulVec_tensorVec, one_mulVec, mulVec_mulVec]
  ext ⟨⟨i, d⟩, c⟩
  simp only [Pi.smul_apply, smul_eq_mul, tensorVec_apply]
  ring

/-- **Correction qubit measured in `Z`** (Litinski, arXiv:1808.02892v3, §3.4 Fig. 12b and §5,
post-corrected rotations): consuming the resource state by measuring `P ⊗ Z ⊗ 1` (outcome `a`),
`1 ⊗ Z ⊗ Y` (outcome `a'`), the correction qubit in `Z` (outcome `e`) and the magic state in `X`
(outcome `b`) performs `P^{e+b} P_{(−1)^a π/8}`: no Clifford correction is applied. -/
theorem correctedBranch_Z {P : Matrix n n ℂ} (hP : P * P = 1) (a a' e b : F2) (ψ : n → ℂ) :
    correctedBranch P σZ a a' e b ψ =
      ((Complex.I * (-1 : ℂ) ^ a'.val) ^ e.val / 2 * ((-1 : ℂ) ^ a.val) ^ e.val *
        ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2)) •
        Matrix.kronVec (Matrix.kronVec ((P ^ e.val * P ^ b.val *
          rot ((-1 : ℝ) ^ a.val * (Real.pi / 8)) P) *ᵥ ψ) (xKet b)) (Pi.single e 1) := by
  have h := correctedBranch_of hP σZ a a' e b ψ ((Complex.I * (-1 : ℂ) ^ a'.val) ^ e.val / 2)
    (P ^ e.val) (Pi.single e 1) (((-1 : ℂ) ^ a.val) ^ e.val) (by
      rw [selective_piFour_Z, mulVec_mulVec, one_kron_Z_pow_mul_eigProj hP, smul_mulVec,
        ← mulVec_mulVec])
  rw [h]
  congr 3
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [mul_assoc]
  · simp only [(ZMod.val_one 2), pow_one, mul_assoc]
    rw [rot_mul_rot hP, show -(Real.pi / 4) + Real.pi / 8 = -(Real.pi / 8) by ring]
    norm_num

/-- **Correction qubit measured in `X`** (Litinski, arXiv:1808.02892v3, §3.4 Fig. 12b and §5,
post-corrected rotations): the same with the correction qubit measured in `X` (outcome `e`)
performs `P^{a'+e+b} P_{−(−1)^a π/8}`, up to the sign of the rotation axis. -/
theorem correctedBranch_X {P : Matrix n n ℂ} (hP : P * P = 1) (a a' e b : F2) (ψ : n → ℂ) :
    correctedBranch P σX a a' e b ψ =
      ((-Complex.I) ^ (a' + e).val / 2 * ((-1 : ℂ) ^ a.val) ^ (a' + e).val *
        ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2)) •
        Matrix.kronVec (Matrix.kronVec ((P ^ (a' + e).val * P ^ b.val *
          rot (-((-1 : ℝ) ^ a.val * (Real.pi / 8))) P) *ᵥ ψ) (xKet b)) (xKet e) := by
  have h := correctedBranch_of hP σX a a' e b ψ ((-Complex.I) ^ (a' + e).val / 2)
    (rot (-(Real.pi / 4)) (((-1 : ℂ) ^ a.val) • P) * P ^ (a' + e).val) (xKet e)
    (((-1 : ℂ) ^ a.val) ^ (a' + e).val) (by
      rw [selective_piFour_X _ one_kron_Z_mul_self, mulVec_mulVec, mul_assoc,
        rot_one_kron_Z_mul_eigProj hP, ← mul_assoc, ((commute_one_kron_Z _).pow_left _).eq,
        mul_assoc, one_kron_Z_pow_mul_eigProj hP, mul_smul_comm, ← mul_assoc,
        kron_one_mul_kron_one, smul_mulVec, ← mulVec_mulVec])
  rw [h]
  refine congrArg (fun M : Matrix n n ℂ =>
    _ • Matrix.kronVec (Matrix.kronVec (M *ᵥ ψ) (xKet b)) (xKet e)) ?_
  have hc : ∀ k : ℕ, Commute (rot (-(Real.pi / 4)) P) (P ^ k) := commute_rot_pow _ P
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp only [ZMod.val_zero, pow_zero, one_smul, mul_one]
    rw [mul_assoc, ← mul_assoc _ (P ^ b.val), ← mul_assoc, ← mul_assoc, (hc _).eq,
      mul_assoc (P ^ _), (hc _).eq, mul_assoc, mul_assoc, rot_mul_rot hP,
      show -(Real.pi / 4) + Real.pi / 8 = -(Real.pi / 8) by ring, mul_assoc, one_mul]
  · simp only [(ZMod.val_one 2), pow_one, neg_smul, one_smul]
    have hneg : rot (-(Real.pi / 4)) (-P) = rot (Real.pi / 4) P := by
      simp [rot, Real.sin_neg, Real.cos_neg]
    have hc' : ∀ k : ℕ, Commute (rot (Real.pi / 4) P) (P ^ k) := commute_rot_pow _ P
    rw [hneg]
    simp only [mul_assoc]
    rw [← mul_assoc (rot _ P) (P ^ _), (hc' _).eq, mul_assoc, ← mul_assoc (rot _ P) (P ^ b.val),
      (hc' _).eq, mul_assoc, ← mul_assoc (rot (Real.pi / 4) P), rot_mul_rot hP, add_neg_cancel,
      rot_zero, one_mul]
    norm_num

/-- The **auto-corrected π/8 rotation** (Litinski, arXiv:1808.02892v3, §3.4, Fig. 12b): the
correction qubit is measured in `Z` if the outcome of `P ⊗ Z` is `+1` (`a = 0`) and in `X`
otherwise. -/
noncomputable def autoCorrected (P : Matrix n n ℂ) (a a' e b : F2) (ψ : n → ℂ) :
    (n × F2) × F2 → ℂ :=
  if a = 0 then correctedBranch P σZ a a' e b ψ else correctedBranch P σX a a' e b ψ

/-- **The auto-corrected π/8 rotation needs no Clifford correction** (Litinski,
arXiv:1808.02892v3, §3.4, Fig. 12b): in every branch the data are left in `P^j P_{π/8}|ψ⟩`, a
π/8 rotation up to a Pauli correction, with a nonzero amplitude. -/
theorem autoCorrected_eq {P : Matrix n n ℂ} (hP : P * P = 1) (a a' e b : F2) (ψ : n → ℂ) :
    ∃ (κ : ℂ) (j : ℕ) (φ : F2 → ℂ), κ ≠ 0 ∧
      autoCorrected P a a' e b ψ =
        κ • Matrix.kronVec (Matrix.kronVec ((P ^ j * rot (Real.pi / 8) P) *ᵥ ψ) (xKet b)) φ := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · have h := correctedBranch_Z hP 0 a' e b ψ
    rw [show ((-1 : ℝ) ^ (0 : F2).val * (Real.pi / 8)) = Real.pi / 8 by simp, ← pow_add] at h
    have h' : autoCorrected P 0 a' e b ψ = correctedBranch P σZ 0 a' e b ψ := by
      unfold autoCorrected
      split_ifs with h0
      exacts [rfl, absurd rfl h0]
    rw [h', h]
    exact ⟨_, _, _, by simp [Complex.exp_ne_zero, Complex.I_ne_zero], rfl⟩
  · have h := correctedBranch_X hP 1 a' e b ψ
    rw [show -((-1 : ℝ) ^ (1 : F2).val * (Real.pi / 8)) = Real.pi / 8 by
      rw [(ZMod.val_one 2)]; ring, ← pow_add] at h
    have h' : autoCorrected P 1 a' e b ψ = correctedBranch P σX 1 a' e b ψ := by
      unfold autoCorrected
      split_ifs with h0
      exacts [absurd h0 (by decide), rfl]
    rw [h', h]
    exact ⟨_, _, _, by simp [Complex.exp_ne_zero, Complex.I_ne_zero], rfl⟩

end Corrected

end Injection

end PauliProductInjection
