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
vectors are `OperatorQEC.tensorVec`. A measurement of an involution `M` with outcome `(−1)^a`
applies the projector `(1 + (−1)^a M)/2` (`eigProj`).

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3, §2,
Fig. 3 (π/8 rotations by consumption of `|m⟩`), §3.4, Fig. 12 (auto-corrected π/8 rotation and
the selective π/4 rotation with `|0⟩` and a `P ⊗ Y` measurement). The rotation convention is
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
    (φ : F2 → ℂ) : (A ⊗ₖ B) *ᵥ tensorVec ψ φ = tensorVec (A *ᵥ ψ) (B *ᵥ φ) := by
  ext ⟨i, c⟩
  simp only [mulVec, dotProduct, tensorVec, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype n] in
theorem tensorVec_apply (ψ : n → ℂ) (φ : F2 → ℂ) (i : n) (c : F2) :
    tensorVec ψ φ (i, c) = ψ i * φ c := rfl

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

private theorem F2_cases (c : F2) : c = 0 ∨ c = 1 := F2.eq_zero_or_eq_one c

private theorem val_one : (1 : F2).val = 1 := rfl

private theorem one_add_one : (1 : F2) + 1 = 0 := rfl

private theorem sum_F2 (f : F2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem pauliZ_mulVec (v : F2 → ℂ) (c : F2) : (σZ *ᵥ v) c = (-1 : ℂ) ^ c.val * v c := by
  simp [Universality.pauliZ, mulVec_diagonal]

theorem pauliX_mulVec (v : F2 → ℂ) (c : F2) : (σX *ᵥ v) c = v (c + 1) := by
  simp only [mulVec, dotProduct, Universality.pauliX, of_apply, sum_F2]
  rcases F2_cases c with rfl | rfl <;> simp [one_add_one]

theorem pauliY_mulVec (v : F2 → ℂ) (c : F2) :
    (σY *ᵥ v) c = Complex.I * (-1 : ℂ) ^ (c + 1).val * v (c + 1) := by
  simp only [mulVec, dotProduct, Universality.pauliY, of_apply, sum_F2]
  rcases F2_cases c with rfl | rfl <;> simp [one_add_one, val_one]

/-- A measurement of `A ⊗ B` on a product vector. -/
theorem eigProj_kronecker_mulVec {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (B : Matrix F2 F2 ℂ) (a : F2) (v : n × F2 → ℂ) :
    eigProj (A ⊗ₖ B) a *ᵥ v = (1 / 2 : ℂ) • (v + ((-1 : ℂ) ^ a.val) • ((A ⊗ₖ B) *ᵥ v)) := by
  rw [eigProj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec]

/-! ### The rotation in exponential form -/

section Rot

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem ofReal_cos_eq (x : ℝ) :
    ((Real.cos x : ℝ) : ℂ) =
      (Complex.exp ((x : ℂ) * Complex.I) + (Complex.exp ((x : ℂ) * Complex.I))⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, ← Complex.exp_neg, neg_mul]

private theorem I_mul_ofReal_sin_eq (x : ℝ) :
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
  rw [← Complex.exp_nat_mul]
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
    eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ tensorVec ψ magicKet) =
      ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2) •
        tensorVec ((P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) *ᵥ ψ)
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
    rcases F2_cases a with rfl | rfl
    · simp
    · simp only [val_one, pow_one, mul_assoc, rot_neg_pi_div_four_mul_rot hP]
      simp
  rw [hstep, eigProj_kronecker_mulVec P σZ a, kronecker_mulVec_tensorVec,
    eigProj_kronecker_mulVec, mulVec_smul, mulVec_add, mulVec_smul, kronecker_mulVec_tensorVec,
    kronecker_mulVec_tensorVec, one_mulVec, one_mulVec]
  ext ⟨i, c⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, pauliX_mulVec, pauliZ_mulVec,
    smul_eq_mul, magicKet, xKet, exp_pi_div_four_eq, ← hζ]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    rcases F2_cases c with rfl | rfl <;>
    simp only [val_one, one_add_one, zero_add, ZMod.val_zero, ↓reduceIte,
      show (1 : F2) ≠ 0 from by decide, pow_zero, pow_one, one_mul, mul_one, mul_zero,
      ← mulVec_mulVec, hR1, rot_mulVec_apply, hcos8, hsin8, hcosn, hsinn] <;>
    field_simp <;> ring

/-- **Corrected π/8 injection** (Litinski, arXiv:1808.02892v3, §2, Fig. 3): after the Pauli
correction `P^b` and the Clifford correction `(P_{π/4})^a`, every branch of the magic-state
consumption leaves the data in `P_{π/8}|ψ⟩`. -/
theorem piEight_injection_corrected (P : Matrix n n ℂ) (hP : P * P = 1) (ψ : n → ℂ)
    (a b : F2) :
    ((rot (Real.pi / 4) P ^ a.val * P ^ b.val) ⊗ₖ (1 : Matrix F2 F2 ℂ)) *ᵥ
        (eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ tensorVec ψ magicKet)) =
      ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) / 2) •
        tensorVec (rot (Real.pi / 8) P *ᵥ ψ) (xKet b) := by
  rw [piEight_injection P hP, mulVec_smul, kronecker_mulVec_tensorVec, one_mulVec,
    mulVec_mulVec]
  congr 3
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    simp only [val_one, ZMod.val_zero, pow_zero, pow_one, one_mul, mul_one, ← mul_assoc]
  · rw [hP, one_mul]
  · rw [rot_mul_rot hP, add_neg_cancel, rot_zero, one_mul]
  · rw [mul_assoc (rot _ P) P P, hP, mul_one, rot_mul_rot hP, add_neg_cancel, rot_zero, one_mul]

/-! ### Probabilities -/

omit [DecidableEq n] in
theorem star_tensorVec_dotProduct (ψ : n → ℂ) (φ : F2 → ℂ) :
    star (tensorVec ψ φ) ⬝ᵥ tensorVec ψ φ = (star ψ ⬝ᵥ ψ) * (star φ ⬝ᵥ φ) := by
  simp only [dotProduct, tensorVec, Pi.star_apply, star_mul', Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem half_sqrt_two_sq : ((√2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
  push_cast; ring

theorem star_xKet_dotProduct (b : F2) : star (xKet b) ⬝ᵥ xKet b = 1 := by
  simp only [dotProduct, xKet, sum_F2, Pi.star_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  rcases F2_cases b with rfl | rfl <;>
    simp only [val_one, ZMod.val_zero, zero_mul, mul_one, pow_zero, pow_one, map_one, map_neg,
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

private theorem star_sign_mul_self (k : ℕ) : star ((-1 : ℂ) ^ k) * (-1 : ℂ) ^ k = 1 := by
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- **Each branch of the π/8 injection has probability `1/4`** (Litinski, arXiv:1808.02892v3,
§2, Fig. 3): for a Hermitian involution `P`, the squared norm of every post-measurement vector
is a quarter of that of `|ψ⟩`. -/
theorem piEight_injection_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) (a b : F2) :
    let v := eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σZ) a *ᵥ tensorVec ψ magicKet)
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := piEight_injection P hP ψ a b
  have hM : star ((P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) *ᵥ ψ) ⬝ᵥ
      ((P ^ b.val * rot (-(Real.pi / 4)) P ^ a.val * rot (Real.pi / 8) P) *ᵥ ψ) =
        star ψ ⬝ᵥ ψ := by
    rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
      simp only [val_one, ZMod.val_zero, pow_zero, pow_one, one_mul, mul_one, ← mulVec_mulVec,
        star_rot_mulVec_dotProduct hP hPh, star_mulVec_dotProduct_self hP hPh]
  have hz : star ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I))
      * ((-1 : ℂ) ^ (a.val * b.val) * Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [star_mul', show ∀ x y u w : ℂ, x * y * (u * w) = (x * u) * (y * w) from
      fun _ _ _ _ ↦ by ring, star_sign_mul_self, Complex.star_def, ← Complex.exp_conj,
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
    eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ tensorVec ψ (Pi.single 0 1)) =
      ((-Complex.I) ^ (a + b).val / 2) •
        tensorVec ((P ^ (a + b).val * rot (-(Real.pi / 4)) P) *ᵥ ψ) (xKet b) := by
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
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl <;>
    rcases F2_cases c with rfl | rfl <;>
    simp only [val_one, one_add_one, zero_add, add_zero, ZMod.val_zero, pow_zero, pow_one,
      one_mul, mul_one, mul_zero, ← mulVec_mulVec, rot_mulVec_apply, hR1, hc, hs,
      Pi.single_apply, show (1 : F2) ≠ 0 from by decide, ↓reduceIte] <;>
    ring_nf <;> simp only [hr2, Complex.I_sq] <;> ring

/-- **Selective π/4 rotation, `Z` branch** (Litinski, arXiv:1808.02892v3, §3.4, Fig. 12):
measuring the ancilla in the `Z` basis instead (outcome `c`) leaves `P^c|ψ⟩ ⊗ |c⟩` times
`(i(−1)^a)^c/2`: the identity up to the Pauli correction `P`. -/
theorem selective_piFour_Z (P : Matrix n n ℂ) (ψ : n → ℂ) (a c : F2) :
    eigProj (1 ⊗ₖ σZ) c *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ tensorVec ψ (Pi.single 0 1)) =
      ((Complex.I * (-1 : ℂ) ^ a.val) ^ c.val / 2) •
        tensorVec ((P ^ c.val) *ᵥ ψ) (Pi.single c 1) := by
  rw [eigProj_kronecker_mulVec P σY a, kronecker_mulVec_tensorVec,
    eigProj_kronecker_mulVec, mulVec_smul, mulVec_add, mulVec_smul, kronecker_mulVec_tensorVec,
    kronecker_mulVec_tensorVec, one_mulVec, one_mulVec]
  ext ⟨i, d⟩
  simp only [Pi.smul_apply, Pi.add_apply, tensorVec_apply, pauliZ_mulVec, pauliY_mulVec,
    smul_eq_mul]
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases c with rfl | rfl <;>
    rcases F2_cases d with rfl | rfl <;>
    simp only [val_one, one_add_one, zero_add, add_zero, ZMod.val_zero, pow_zero, pow_one,
      one_mul, mul_one, mul_zero, Pi.single_apply, show (1 : F2) ≠ 0 from by decide,
      show (0 : F2) ≠ 1 from by decide, ↓reduceIte, one_mulVec] <;>
    ring

/-- Each branch of the selective π/4 rotation (`X` measurement) has probability `1/4`. -/
theorem selective_piFour_X_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) (a b : F2) :
    let v := eigProj (1 ⊗ₖ σX) b *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ tensorVec ψ (Pi.single 0 1))
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := selective_piFour_X P hP ψ a b
  have hM : star ((P ^ (a + b).val * rot (-(Real.pi / 4)) P) *ᵥ ψ) ⬝ᵥ
      ((P ^ (a + b).val * rot (-(Real.pi / 4)) P) *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rcases F2_cases (a + b) with h | h <;> rw [h] <;>
      simp only [val_one, ZMod.val_zero, pow_zero, pow_one, one_mul, ← mulVec_mulVec,
        star_rot_mulVec_dotProduct hP hPh, star_mulVec_dotProduct_self hP hPh]
  have hz : star ((-Complex.I) ^ (a + b).val) * (-Complex.I) ^ (a + b).val = 1 := by
    rw [star_pow, ← mul_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, mul_neg,
      Complex.I_mul_I, neg_neg, one_pow]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_tensorVec_dotProduct,
    star_xKet_dotProduct, mul_one, smul_eq_mul, smul_eq_mul, hM, star_unit_mul_self hz]

/-- Each branch of the selective π/4 rotation (`Z` measurement) has probability `1/4`. -/
theorem selective_piFour_Z_prob {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (ψ : n → ℂ) (a c : F2) :
    let v := eigProj (1 ⊗ₖ σZ) c *ᵥ (eigProj (P ⊗ₖ σY) a *ᵥ tensorVec ψ (Pi.single 0 1))
    star v ⬝ᵥ v = (1 / 4 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  intro v
  have hv : v = _ := selective_piFour_Z P ψ a c
  have hM : star ((P ^ c.val) *ᵥ ψ) ⬝ᵥ ((P ^ c.val) *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rcases F2_cases c with rfl | rfl <;>
      simp only [val_one, ZMod.val_zero, pow_zero, pow_one, one_mulVec,
        star_mulVec_dotProduct_self hP hPh]
  have hsingle : star (Pi.single c (1 : ℂ)) ⬝ᵥ Pi.single c 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hz : star ((Complex.I * (-1 : ℂ) ^ a.val) ^ c.val) *
      (Complex.I * (-1 : ℂ) ^ a.val) ^ c.val = 1 := by
    rw [star_pow, ← mul_pow, star_mul', show star Complex.I * star ((-1 : ℂ) ^ a.val) *
        (Complex.I * (-1 : ℂ) ^ a.val) =
          (star Complex.I * Complex.I) * (star ((-1 : ℂ) ^ a.val) * (-1 : ℂ) ^ a.val) by ring,
      star_sign_mul_self, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul, one_pow]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_tensorVec_dotProduct, hsingle,
    mul_one, smul_eq_mul, smul_eq_mul, hM, star_unit_mul_self hz]

end Injection

end PauliProductInjection
