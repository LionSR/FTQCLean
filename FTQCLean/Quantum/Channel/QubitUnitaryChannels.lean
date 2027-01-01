/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.MagicPolytope
import FTQCLean.FT.Synthesis.SolovayKitaev.Theorem
import FTQCLean.Quantum.Channel.ErrorModels
import FTQCLean.Quantum.Channel.Diamond.IndependentNoise
import QICLean.Algebra.Kronecker.PartialTranspose

/-!
# Unitary channels of a qubit and rotations of the Bloch sphere

A channel with a single Kraus operator is the conjugation by a unitary; two unitaries give the
same channel exactly when they differ by a phase; the unitary channels of a qubit are the
rotations of the Bloch sphere, and no channel acts on the Bloch sphere as an orthogonal map of
determinant `-1`.

## Main statements

* `isTP_single_iff`: a map `ρ ↦ A ρ A†` is trace-preserving exactly when `A` is unitary.
* `single_map_eq_iff`: two unitaries define the same channel exactly when one is a phase times
  the other; `single_pauliY_map` (`Y` and `X Z`) and `single_rot_map` (`R_θ` and
  `diag(1, e^{2iθ})`) are the two examples of the source.
* `exists_su_single_map_eq`, `su_single_map_eq_iff`: every one-qubit unitary channel comes from
  an element of `SU(2)`, and two elements of `SU(2)` give the same channel exactly when they are
  equal up to sign.
* `exists_rotation_conj_bloch`: a unitary acts on Bloch vectors by an element of `SO(3)`.
* `conj_bloch_pauli`, `conj_bloch_rot`: `X`, `Y`, `Z` are the rotations by `π` about the three
  axes, and `R_θ` is the rotation by `2θ` about the `Z` axis.
* `not_exists_kraus_reflection`: no completely positive map sends the state with Bloch vector
  `r` to the state with Bloch vector `O r`, for `O` orthogonal of determinant `-1`.
* `transpose_bloch`, `not_posSemidef_partialTranspose_bell`: the transpose is the reflection in
  the `XZ` plane, and applied to one half of a Bell state it gives a matrix that is not positive.

**Local fix.** The source calls the set of physically distinct one-qubit unitary channels the
group `SU(2)`. By `su_single_map_eq_iff` the elements `V` and `-V` of `SU(2)` give the same
channel, so that the set is `SU(2)` modulo sign.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 1.2.1, eqs. (1.2)-(1.10), pp. 10-11.
-/

open Matrix MagicPolytope MagicTwirl
open Universality (su2OfAxis su2OfAxis_00 su2OfAxis_01 su2OfAxis_10 su2OfAxis_11
  su2OfAxis_conjTranspose exists_su2OfAxis_of_mem_specialUnitaryGroup rotAxis rot_eq_rotAxis_ez ez)
open scoped ComplexOrder MatrixOrder

namespace QubitUnitary

/-! ### Channels with one Kraus operator -/

section Single

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A channel with one Kraus operator is unitary** (Gottesman, eq. (1.2), p. 10): the map
`ρ ↦ A ρ A†` is trace-preserving exactly when `A` is unitary. -/
theorem isTP_single_iff {A : Matrix n n ℂ} :
    (KrausFamily.single A).IsTP ↔ A ∈ Matrix.unitaryGroup n ℂ := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, mem_unitaryGroup_iff',
    star_eq_conjTranspose]

/-- **An overall phase has no physical significance** (Gottesman, Section 1.2.1, p. 11): two
unitaries define the same channel exactly when one is a phase times the other. -/
theorem single_map_eq_iff [Nonempty n] {U V : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    (∀ ρ, (KrausFamily.single U).map ρ = (KrausFamily.single V).map ρ) ↔
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ U = μ • V := by
  have hU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hV1 : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
  have hV2 : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  constructor
  · intro h
    have hc : ∀ ρ, ρ * (Vᴴ * U) = Vᴴ * U * ρ := by
      intro ρ
      have h1 := h ρ
      rw [KrausFamily.map_single, KrausFamily.map_single] at h1
      calc ρ * (Vᴴ * U) = Vᴴ * V * ρ * (Vᴴ * U) := by rw [hV1, Matrix.one_mul]
        _ = Vᴴ * (V * ρ * Vᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (U * ρ * Uᴴ) * U := by rw [h1]
        _ = Vᴴ * U * ρ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * U * ρ := by rw [hU1, Matrix.mul_one]
    obtain ⟨μ, hμ⟩ := mem_range_scalar_iff_commute_single'.2
      fun i j ↦ (commute_iff_eq _ _).2 (hc (single i j 1))
    have hUV : U = μ • V := by
      calc U = V * Vᴴ * U := by rw [hV2, Matrix.one_mul]
        _ = V * (Vᴴ * U) := Matrix.mul_assoc _ _ _
        _ = V * (μ • (1 : Matrix n n ℂ)) := by
          rw [← hμ, scalar_apply, smul_one_eq_diagonal]
        _ = μ • V := by rw [Matrix.mul_smul, Matrix.mul_one]
    refine ⟨μ, ?_, hUV⟩
    have h1 : (star μ * μ) • (1 : Matrix n n ℂ) = 1 := by
      have h2 := hU1
      rw [hUV, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV1, smul_smul] at h2
      exact h2
    obtain ⟨i⟩ := ‹Nonempty n›
    have h2 := congrFun (congrFun h1 i) i
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
      Complex.conj_mul'] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h2)
  · rintro ⟨μ, hμ, rfl⟩ ρ
    rw [KrausFamily.map_single, KrausFamily.map_single, conjTranspose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj', hμ]
    simp

end Single

/-- **`Y` and `X Z` are the same channel** (Gottesman, eqs. (1.8)-(1.9), p. 11). -/
theorem single_pauliY_map (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (KrausFamily.single pauliY).map ρ = (KrausFamily.single (pauliX * pauliZ)).map ρ := by
  have hXZ : pauliX * pauliZ ∈ Matrix.unitaryGroup (ZMod 2) ℂ :=
    mul_mem (mem_unitaryGroup_iff'.2 pauliX_conjTranspose_mul_self)
      (mem_unitaryGroup_iff'.2 pauliZ_conjTranspose_mul_self)
  exact (single_map_eq_iff (mem_unitaryGroup_iff'.2 pauliY_conjTranspose_mul_self) hXZ).2
    ⟨Complex.I, Complex.norm_I, rfl⟩ ρ

/-- `R_θ = e^{-iθ} diag(1, e^{2iθ})` (Gottesman, eq. (1.10), p. 11). -/
theorem rot_eq_smul (θ : ℝ) :
    Qubit.rot θ = Complex.exp (-(θ * Complex.I)) •
      Matrix.diagonal fun a : ZMod 2 ↦ if a = 0 then 1 else Complex.exp (2 * θ * Complex.I) := by
  refine qubit_ext ?_ ?_ ?_ ?_
  · simp [Qubit.rot]
  · simp [Qubit.rot]
  · simp [Qubit.rot]
  · rw [Matrix.smul_apply, diagonal_apply_eq, Qubit.rot, diagonal_apply_eq,
      ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), smul_eq_mul, ← Complex.exp_add,
      show (1 : F2).val + 1 = 2 from rfl]
    congr 1
    ring

/-- **`R_θ` is the same channel as `diag(1, e^{2iθ})`** (Gottesman, after eq. (1.10), p. 11). -/
theorem single_rot_map (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (KrausFamily.single (Qubit.rot θ)).map ρ = (KrausFamily.single
      (Matrix.diagonal fun a : ZMod 2 ↦
        if a = 0 then 1 else Complex.exp (2 * θ * Complex.I))).map ρ := by
  have hn : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  rw [rot_eq_smul, KrausFamily.map_single, KrausFamily.map_single, conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj', hn]
  simp

/-! ### The group `SU(2)` -/

/-- **Every one-qubit unitary channel comes from `SU(2)`** (Gottesman, Section 1.2.1, p. 11). -/
theorem exists_su_single_map_eq {U : Matrix F2 F2 ℂ} (hU : U ∈ Matrix.unitaryGroup F2 ℂ) :
    ∃ V ∈ Matrix.specialUnitaryGroup F2 ℂ,
      ∀ ρ, (KrausFamily.single U).map ρ = (KrausFamily.single V).map ρ := by
  obtain ⟨μ, hμ, hV⟩ := Matrix.exists_phase_mem_specialUnitaryGroup ⟨U, hU⟩
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at hμ
  refine ⟨_, hV, (single_map_eq_iff hU hV.1).2 ⟨μ, hμ, ?_⟩⟩
  rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]

/-- **Two elements of `SU(2)` give the same channel exactly when they are equal up to sign**:
the set of one-qubit unitary channels is `SU(2)` modulo `±1` (Gottesman, Section 1.2.1, p. 11,
where the sign is not mentioned). -/
theorem su_single_map_eq_iff {U V : Matrix F2 F2 ℂ} (hU : U ∈ Matrix.specialUnitaryGroup F2 ℂ)
    (hV : V ∈ Matrix.specialUnitaryGroup F2 ℂ) :
    (∀ ρ, (KrausFamily.single U).map ρ = (KrausFamily.single V).map ρ) ↔ U = V ∨ U = -V := by
  rw [single_map_eq_iff hU.1 hV.1]
  constructor
  · rintro ⟨μ, -, h⟩
    have hd := congrArg Matrix.det h
    rw [Matrix.det_smul, show U.det = 1 from hU.2, show V.det = 1 from hV.2, mul_one,
      show Fintype.card F2 = 2 from rfl] at hd
    rcases sq_eq_one_iff.mp hd.symm with rfl | rfl
    · exact .inl (by rw [h, one_smul])
    · exact .inr (by rw [h, neg_one_smul])
  · rintro (rfl | rfl)
    · exact ⟨1, norm_one, (one_smul _ _).symm⟩
    · exact ⟨-1, by simp, by rw [neg_one_smul]⟩

/-! ### Rotations of the Bloch sphere -/

section Entries

variable (r : Fin 3 → ℝ)

theorem bloch_00 : bloch r 0 0 = ⟨(1 + r 2) / 2, 0⟩ := by
  apply Complex.ext <;>
    simp [bloch, sigma, Fin.sum_univ_three, xzMat_apply, sigmaX, sigmaY, sigmaZ]
  ring

theorem bloch_01 : bloch r 0 1 = ⟨r 0 / 2, -(r 1 / 2)⟩ := by
  apply Complex.ext <;>
    simp [bloch, sigma, Fin.sum_univ_three, xzMat_apply, sigmaX, sigmaY, sigmaZ,
      (F2.add_self 1), (ZMod.val_one 2)] <;> ring

theorem bloch_10 : bloch r 1 0 = ⟨r 0 / 2, r 1 / 2⟩ := by
  apply Complex.ext <;>
    simp [bloch, sigma, Fin.sum_univ_three, xzMat_apply, sigmaX, sigmaY, sigmaZ] <;> ring

theorem bloch_11 : bloch r 1 1 = ⟨(1 - r 2) / 2, 0⟩ := by
  apply Complex.ext <;>
    simp [bloch, sigma, Fin.sum_univ_three, xzMat_apply, sigmaX, sigmaY, sigmaZ,
      (F2.add_self 1), (ZMod.val_one 2)]
  ring

end Entries

/-- The rotation of `ℝ³` by the unit quaternion `(c, x, y, z)` (Euler-Rodrigues matrix). -/
def quatRot (c x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - c * z), 2 * (x * z + c * y);
    2 * (x * y + c * z), c ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - c * x);
    2 * (x * z - c * y), 2 * (y * z + c * x), c ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]

theorem quatRot_mem {c x y z : ℝ} (h : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    quatRot c x y z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  have h2 : (c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 = 1 := by rw [h, one_pow]
  have h3 : (c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 3 = 1 := by rw [h, one_pow]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatRot, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith [h2]
  · simp only [quatRot, det_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_two, cons_val_fin_one, head_cons, tail_cons, head_fin_const]
    linear_combination h3

/-- The conjugation by `c - i (x X + y Y + z Z)` acts on Bloch vectors by `quatRot c x y z`. -/
theorem conj_bloch_su2OfAxis (c x y z : ℝ) (h : c ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (r : Fin 3 → ℝ) :
    su2OfAxis c x y z * bloch r * (su2OfAxis c x y z)ᴴ = bloch (quatRot c x y z *ᵥ r) := by
  rw [su2OfAxis_conjTranspose]
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, sum_zmod_two, su2OfAxis_00, su2OfAxis_01, su2OfAxis_10,
      su2OfAxis_11, bloch_00, bloch_01, bloch_10, bloch_11] <;>
    apply Complex.ext <;>
    simp [quatRot, mulVec, dotProduct, Fin.sum_univ_three] <;>
    linarith [h]

/-- **A unitary rotates the Bloch sphere** (Gottesman, Section 1.2.1, p. 11): conjugation by a
one-qubit unitary acts on Bloch vectors by an element of `SO(3)`. -/
theorem exists_rotation_conj_bloch {U : Matrix F2 F2 ℂ} (hU : U ∈ Matrix.unitaryGroup F2 ℂ) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ r, (KrausFamily.single U).map (bloch r) = bloch (O *ᵥ r) := by
  obtain ⟨V, hV, hUV⟩ := exists_su_single_map_eq hU
  obtain ⟨c, x, y, z, h, rfl⟩ := exists_su2OfAxis_of_mem_specialUnitaryGroup hV
  refine ⟨_, quatRot_mem h, fun r ↦ ?_⟩
  rw [hUV, KrausFamily.map_single, conj_bloch_su2OfAxis _ _ _ _ h]

/-- The rotation by the angle `φ` about the coordinate axis `i` of `ℝ³`. -/
noncomputable def axisRot (i : Fin 3) (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k ↦ if j = k then (if j = i then 1 else Real.cos φ)
    else if j = i ∨ k = i then 0 else if k = j + 1 then -Real.sin φ else Real.sin φ

/-- **`X`, `Y` and `Z` are the rotations by `π` about the three axes** (Gottesman, Section 1.2.1,
p. 11): the Pauli matrix `i + 1` of `qubitPauli = ![I, X, Y, Z]` acts on Bloch vectors as the
rotation by `π` about the axis `i`. -/
theorem conj_bloch_pauli (i : Fin 3) (r : Fin 3 → ℝ) :
    (KrausFamily.single (qubitPauli i.succ)).map (bloch r) =
      bloch (axisRot i Real.pi *ᵥ r) := by
  rw [KrausFamily.map_single]
  fin_cases i <;> refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, sum_zmod_two, qubitPauli, conjTranspose_apply, bloch_00, bloch_01,
      bloch_10, bloch_11] <;>
    apply Complex.ext <;>
    simp [axisRot, mulVec, dotProduct] <;> ring

/-- **`R_θ` is the rotation by `2θ` about the `Z` axis** (Gottesman, Section 1.2.1, p. 11). -/
theorem conj_bloch_rot (θ : ℝ) (r : Fin 3 → ℝ) :
    (KrausFamily.single (Qubit.rot θ)).map (bloch r) = bloch (axisRot 2 (2 * θ) *ᵥ r) := by
  have h : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  rw [KrausFamily.map_single, rot_eq_rotAxis_ez, rotAxis,
    conj_bloch_su2OfAxis _ _ _ _ (by simp [ez])]
  congr 1
  funext j
  fin_cases j <;>
    simp [quatRot, axisRot, ez, mulVec, dotProduct, Fin.sum_univ_three, Real.cos_two_mul,
      Real.sin_two_mul, h] <;> ring

/-! ### Reflections of the Bloch sphere -/

/-- The Kraus operators of a map `E` with `E 1 = 1` intertwine a Hermitian unitary `S` whose
image `T = E S` is again a Hermitian unitary: `A S = T A`. -/
theorem op_mul_eq_of_map_sq {n : Type} [Fintype n] [DecidableEq n] (K : KrausFamily n n)
    {S T : Matrix n n ℂ} (h1 : K.map 1 = 1) (hS : Sᴴ = S) (hS2 : S * S = 1) (hT : Tᴴ = T)
    (hT2 : T * T = 1) (hST : K.map S = T) (i : K.Index) : K.op i * S = T * K.op i := by
  have hsum : ∑ i, (K.op i * S - T * K.op i) * (K.op i * S - T * K.op i)ᴴ = 0 := by
    have hterm : ∀ i, (K.op i * S - T * K.op i) * (K.op i * S - T * K.op i)ᴴ =
        K.op i * 1 * (K.op i)ᴴ - K.op i * S * (K.op i)ᴴ * T - T * (K.op i * S * (K.op i)ᴴ) +
          T * (K.op i * 1 * (K.op i)ᴴ) * T := by
      intro i
      have hc : (K.op i * S - T * K.op i)ᴴ = S * (K.op i)ᴴ - (K.op i)ᴴ * T := by
        rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hS, hT]
      have h2 : K.op i * S * (S * (K.op i)ᴴ) = K.op i * 1 * (K.op i)ᴴ := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc (K.op i) S S, hS2]
      rw [hc, sub_mul, mul_sub, mul_sub, h2, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← KrausFamily.map_apply]
    rw [h1, hST, Matrix.mul_one, hT2]
    abel
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose
      (K.op j * S - T * K.op j))).mp hsum i (Finset.mem_univ i)
  exact sub_eq_zero.mp (self_mul_conjTranspose_eq_zero.mp hz)

/-- The matrix `v · σ = v_x X + v_y Y + v_z Z`. -/
noncomputable def dotSigma (v : Fin 3 → ℝ) : Matrix F2 F2 ℂ :=
  bloch v - bloch (-v)

section DotSigma

variable (v : Fin 3 → ℝ)

theorem dotSigma_00 : dotSigma v 0 0 = ⟨v 2, 0⟩ := by
  rw [dotSigma, Matrix.sub_apply, bloch_00, bloch_00]
  apply Complex.ext <;> simp
  ring

theorem dotSigma_01 : dotSigma v 0 1 = ⟨v 0, -v 1⟩ := by
  rw [dotSigma, Matrix.sub_apply, bloch_01, bloch_01]
  apply Complex.ext <;> simp <;> ring

theorem dotSigma_10 : dotSigma v 1 0 = ⟨v 0, v 1⟩ := by
  rw [dotSigma, Matrix.sub_apply, bloch_10, bloch_10]
  apply Complex.ext <;> simp <;> ring

theorem dotSigma_11 : dotSigma v 1 1 = ⟨-v 2, 0⟩ := by
  rw [dotSigma, Matrix.sub_apply, bloch_11, bloch_11]
  apply Complex.ext <;> simp
  ring

theorem dotSigma_conjTranspose : (dotSigma v)ᴴ = dotSigma v := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [conjTranspose_apply, dotSigma_00, dotSigma_01, dotSigma_10, dotSigma_11] <;>
    apply Complex.ext <;> simp

theorem dotSigma_mul_self (h : v ⬝ᵥ v = 1) : dotSigma v * dotSigma v = 1 := by
  rw [dotProduct, Fin.sum_univ_three] at h
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, sum_zmod_two, dotSigma_00, dotSigma_01, dotSigma_10,
      dotSigma_11] <;>
    apply Complex.ext <;> simp <;> linarith [h]

/-- The product of three matrices `u · σ`, `v · σ`, `w · σ` of an orthonormal frame is `i` times
the determinant of the frame. -/
theorem dotSigma_mul_mul (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * Oᵀ = 1) :
    dotSigma (O 0) * dotSigma (O 1) * dotSigma (O 2) = (Complex.I * O.det) • 1 := by
  have hij : ∀ i j, O i 0 * O j 0 + O i 1 * O j 1 + O i 2 * O j 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    rw [← hO, Matrix.mul_apply, Fin.sum_univ_three]
    rfl
  have h01 : O 0 0 * O 1 0 + O 0 1 * O 1 1 + O 0 2 * O 1 2 = 0 := by simpa using hij 0 1
  have h02 : O 0 0 * O 2 0 + O 0 1 * O 2 1 + O 0 2 * O 2 2 = 0 := by simpa using hij 0 2
  have h12 : O 1 0 * O 2 0 + O 1 1 * O 2 1 + O 1 2 * O 2 2 = 0 := by simpa using hij 1 2
  have hk : ∀ k, O 2 k * (O 0 0 * O 1 0 + O 0 1 * O 1 1 + O 0 2 * O 1 2) -
      O 1 k * (O 0 0 * O 2 0 + O 0 1 * O 2 1 + O 0 2 * O 2 2) +
      O 0 k * (O 1 0 * O 2 0 + O 1 1 * O 2 1 + O 1 2 * O 2 2) = 0 := by
    intro k
    rw [h01, h02, h12]
    ring
  rw [det_fin_three]
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, sum_zmod_two, dotSigma_00, dotSigma_01, dotSigma_10,
      dotSigma_11] <;>
    apply Complex.ext <;> simp
  · linarith [hk 2]
  · ring
  · linarith [hk 0]
  · linarith [hk 1]
  · linarith [hk 0]
  · linarith [hk 1]
  · linarith [hk 2]
  · ring

end DotSigma

/-- **A reflection of the Bloch sphere is not completely positive** (Gottesman, Section 1.2.1,
p. 11): for `O` orthogonal of determinant `-1`, no finite family of Kraus operators sends the
state with Bloch vector `r` to the state with Bloch vector `O r` for every `r` of the ball. -/
theorem not_exists_kraus_reflection {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : O.det = -1) :
    ¬ ∃ K : KrausFamily F2 F2, ∀ r : Fin 3 → ℝ, r ⬝ᵥ r ≤ 1 →
      K.map (bloch r) = bloch (O *ᵥ r) := by
  rintro ⟨K, hK⟩
  have hOO : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' _ _).mp hO
  have hb0 : (1 : Matrix F2 F2 ℂ) = (2 : ℂ) • bloch 0 := by simp [bloch]
  have h1 : K.map 1 = 1 := by
    rw [hb0, map_smul, hK 0 (by simp), mulVec_zero]
  -- the images of the three Pauli matrices
  have hb : ∀ i : Fin 3, K.map (dotSigma (Pi.single i 1)) = dotSigma (Oᵀ i) := by
    intro i
    have hc : O *ᵥ Pi.single i 1 = Oᵀ i := by
      rw [mulVec_single_one]
      rfl
    rw [dotSigma, map_sub, hK _ (by simp), hK _ (by simp), mulVec_neg, hc, dotSigma]
  have hunit : ∀ i, Oᵀ i ⬝ᵥ Oᵀ i = 1 := by
    intro i
    have h := congrFun (congrFun hOO i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    exact h
  have hint : ∀ (i : Fin 3) (k : K.Index),
      K.op k * dotSigma (Pi.single i 1) = dotSigma (Oᵀ i) * K.op k := fun i k ↦
    op_mul_eq_of_map_sq K h1 (dotSigma_conjTranspose _) (dotSigma_mul_self _ (by simp))
      (dotSigma_conjTranspose _) (dotSigma_mul_self _ (hunit i)) (hb i) k
  -- the product of the three Pauli matrices is `i`, the product of the images is `-i`
  have hI : dotSigma (Pi.single 0 1) * dotSigma (Pi.single 1 1) * dotSigma (Pi.single 2 1) =
      Complex.I • (1 : Matrix F2 F2 ℂ) := by
    have h := dotSigma_mul_mul 1 (by simp)
    rw [det_one, Complex.ofReal_one, mul_one] at h
    have hs : ∀ i : Fin 3, (Pi.single i 1 : Fin 3 → ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i := by
      intro i
      funext j
      rw [Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    rw [hs, hs, hs, h]
  have hI' : dotSigma (Oᵀ 0) * dotSigma (Oᵀ 1) * dotSigma (Oᵀ 2) =
      -(Complex.I • (1 : Matrix F2 F2 ℂ)) := by
    rw [dotSigma_mul_mul Oᵀ (by rw [transpose_transpose]; exact hOO), det_transpose, hdet,
      ← neg_smul]
    simp
  have hzero : ∀ k, K.op k = 0 := by
    intro k
    have h : K.op k * (Complex.I • (1 : Matrix F2 F2 ℂ)) =
        -(Complex.I • (1 : Matrix F2 F2 ℂ)) * K.op k := by
      rw [← hI', ← hI]
      calc K.op k * (dotSigma (Pi.single 0 1) * dotSigma (Pi.single 1 1) *
            dotSigma (Pi.single 2 1))
          = K.op k * dotSigma (Pi.single 0 1) * dotSigma (Pi.single 1 1) *
              dotSigma (Pi.single 2 1) := by simp only [Matrix.mul_assoc]
        _ = dotSigma (Oᵀ 0) * (K.op k * dotSigma (Pi.single 1 1)) *
              dotSigma (Pi.single 2 1) := by rw [hint 0 k, Matrix.mul_assoc _ (K.op k)]
        _ = dotSigma (Oᵀ 0) * dotSigma (Oᵀ 1) * (K.op k * dotSigma (Pi.single 2 1)) := by
          rw [hint 1 k]
          simp only [Matrix.mul_assoc]
        _ = dotSigma (Oᵀ 0) * dotSigma (Oᵀ 1) * dotSigma (Oᵀ 2) * K.op k := by
          rw [hint 2 k]
          simp only [Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul,
      eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at h
    refine h.resolve_left ?_
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h2 : K.map 1 = 0 := by
    rw [KrausFamily.map_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1] at h2
  exact one_ne_zero h2

/-- **The transpose is the reflection of the Bloch sphere in the `XZ` plane** (Gottesman,
Section 1.2.1, p. 11). -/
theorem transpose_bloch (r : Fin 3 → ℝ) : (bloch r)ᵀ = bloch ![r 0, -r 1, r 2] := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [transpose_apply, bloch_00, bloch_01, bloch_10, bloch_11] <;>
    apply Complex.ext <;> simp [neg_div]

/-- The partial transpose of the first qubit is the transpose on the first factor. -/
theorem partialTransposeFst_kronecker (A B : Matrix F2 F2 ℂ) :
    partialTransposeFst (Matrix.kroneckerMap (· * ·) A B) =
      Matrix.kroneckerMap (· * ·) Aᵀ B := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  rfl

/-- **The transpose of one half of an entangled state is not positive** (Gottesman,
Section 1.2.1, p. 11): the partial transpose of the Bell state `(|00⟩ + |11⟩)/√2` has a negative
expectation value in the state proportional to `|01⟩ - |10⟩`. -/
theorem not_posSemidef_partialTranspose_bell :
    ¬ (partialTransposeFst (IndependentNoise.maxEntProj F2)).PosSemidef := by
  intro h
  have h1 := h.dotProduct_mulVec_nonneg (fun a : F2 × F2 ↦
    if a = (0, 1) then 1 else if a = (1, 0) then -1 else 0)
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have he : ∀ a b : F2 × F2, partialTransposeFst (IndependentNoise.maxEntProj F2) a b =
      if b.1 = a.2 ∧ a.1 = b.2 then 1 / 2 else 0 := by
    intro a b
    rw [partialTransposeFst_apply, IndependentNoise.maxEntProj, vecMulVec_apply, Pi.star_apply]
    simp only [Capacity.maxEntVec, ZMod.card, Nat.cast_ofNat, Complex.ofReal_inv]
    by_cases ha : b.1 = a.2 <;> by_cases hb : a.1 = b.2 <;> simp [ha, hb]
    simpa using hs
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, sum_zmod_two, he, Pi.star_apply] at h1
  simp only [Prod.ext_iff] at h1
  have h2 := (Complex.le_def.mp h1).1
  norm_num at h2

end QubitUnitary
