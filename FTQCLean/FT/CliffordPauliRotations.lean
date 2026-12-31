/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LitinskiNormalForm

/-!
# Clifford unitaries as products of π/4 Pauli rotations

Every Clifford unitary is, up to a phase, a product of rotations `P_{±π/4}` about Hermitian Pauli
operators. With `FTQCLean.FT.LitinskiNormalForm` this writes a Clifford+T circuit entirely in
terms of Pauli product rotations.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3, §2,
Fig. 1 (the Hadamard gate, the phase gate and `CNOT` as π/4 rotations).

## Main statements

* `LitinskiNormalForm.hadamard_eq`, `LitinskiNormalForm.cnot_eq`: the gates of Fig. 1.
* `LitinskiNormalForm.exists_eq_smul_prod_rot`: every Clifford unitary is a phase times a product
  of π/4 rotations about Hermitian Pauli operators.
-/

open Matrix

namespace LitinskiNormalForm

open PauliRotationCalculus PauliProductInjection

/-! ### Clifford unitaries as products of π/4 rotations -/

section CliffordRotations

theorem ofReal_sqrt_two_pow_three : ((√2 : ℝ) : ℂ) ^ 3 = 2 * ((√2 : ℝ) : ℂ) := by
  rw [pow_succ, Clifford.ofReal_sqrt_two_sq]

theorem ofReal_sqrt_two_pow_four : ((√2 : ℝ) : ℂ) ^ 4 = 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, Clifford.ofReal_sqrt_two_sq]
  norm_num

/-- Closes an identity of complex scalars polynomial in `i` and `√2`. -/
local macro "iring" : tactic =>
  `(tactic| (
      ring_nf
      try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four,
        Clifford.ofReal_sqrt_two_sq, ofReal_sqrt_two_pow_three, ofReal_sqrt_two_pow_four]
      try ring_nf))

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem rot_neg_eq (φ : ℝ) (P : A) : rot (-φ) P = rot φ (-P) := by
  simp [rot, Real.sin_neg, Real.cos_neg]

/-- **The Hadamard gate as π/4 rotations** (Litinski, arXiv:1808.02892v3, §2):
`(X + Z)/√2 = i Z_{π/4} X_{π/4} Z_{π/4}` for anticommuting involutions `X`, `Z`. -/
theorem smul_rot_mul_rot_mul_rot {X Z : A} (hZ : Z * Z = 1)
    (hXZ : X * Z = -(Z * X)) :
    Complex.I • (rot (Real.pi / 4) Z * rot (Real.pi / 4) X * rot (Real.pi / 4) Z) =
      ((√2 / 2 : ℝ) : ℂ) • (X + Z) := by
  have hZXZ : Z * X * Z = -X := by
    rw [mul_assoc, hXZ, mul_neg, ← mul_assoc, hZ, one_mul]
  simp only [rot, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, hZ, hZXZ, smul_sub, smul_neg, ← mul_assoc, hXZ,
    smul_add]
  match_scalars <;> iring

/-- **The controlled Pauli gate as π/4 rotations** (Litinski, arXiv:1808.02892v3, §2, Fig. 1):
for commuting involutions `P`, `Q`, `(1 + P + Q − PQ)/2 = e^{iπ/4} P_{π/4} Q_{π/4} (−PQ)_{π/4}`.
For `P = Z_c`, `Q = X_t` the left side is the controlled-NOT. -/
theorem half_eq_exp_smul_rot {P Q : A} (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : Q * P = P * Q) :
    (1 / 2 : ℂ) • (1 + P + Q - P * Q) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) •
        (rot (Real.pi / 4) P * rot (Real.pi / 4) Q * rot (Real.pi / 4) (-(P * Q))) := by
  have h1 : Q * (P * Q) = P := by rw [← mul_assoc, hPQ, mul_assoc, hQ, mul_one]
  have h2 : P * (P * Q) = Q := by rw [← mul_assoc, hP, one_mul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  simp only [rot, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, smul_neg, sub_neg_eq_add,
    mul_add, add_mul, mul_assoc, h1, h2, hP, smul_add, smul_sub]
  match_scalars <;> iring

end CliffordRotations

section PauliCliffordRotations

open Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (ι → F2) (ι → F2) ℂ

omit [Fintype ι] in
private theorem eq_add_single_iff' (j : ι) (t s : ι → F2) :
    t = s + Pi.single j 1 ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j + 1 := by
  constructor
  · intro ht
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [Pi.single_eq_of_ne hi] using congrFun ht i
    · simpa using congrFun ht j
  · rintro ⟨hne, hj⟩
    ext i
    by_cases hi : i = j
    · subst hi; simpa using hj
    · simp [Pi.single_eq_of_ne hi, hne i hi]

omit [Fintype ι] [DecidableEq ι] in
private theorem eq_iff' (j : ι) (t s : ι → F2) :
    t = s ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j := by
  constructor
  · intro ht; exact ⟨fun i _ ↦ congrFun ht i, congrFun ht j⟩
  · rintro ⟨hne, hj⟩; ext i; by_cases hi : i = j <;> simp_all

private theorem inv_sqrt_two : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 / 2 : ℝ) : ℂ) := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination Clifford.ofReal_sqrt_two_sq / 2
  exact inv_eq_of_mul_eq_one_right h

theorem commute_Z_X {a b : ι} (hab : a ≠ b) : Commute (Z a : Pauli ι) (X b) := by
  change Z a * X b = X b * Z a
  ext <;> simp [Pi.single_apply, hab, add_comm]

/-- The Hadamard gate is `(X + Z)/√2`. -/
theorem hadamard_eq (j : ι) :
    Clifford.hadamard j = ((√2 / 2 : ℝ) : ℂ) • (toMatrix (X j) + toMatrix (Z j)) := by
  ext t s
  rw [Clifford.hadamard, Qubit.onSite_apply, Matrix.smul_apply, Matrix.add_apply,
    toMatrix_X_apply, toMatrix_Z_apply]
  simp only [eq_add_single_iff' j, eq_iff' j, _root_.Qubit.hadamard,
    Matrix.smul_apply, Matrix.of_apply, inv_sqrt_two]
  by_cases hoff : ∀ i ≠ j, t i = s i
  · simp only [iff_true_intro hoff, true_and, ↓reduceIte]
    rcases F2.eq_zero_or_eq_one (s j) with hs | hs <;>
      rcases F2.eq_zero_or_eq_one (t j) with ht | ht <;>
      simp [hs, ht, show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 from rfl]
  · simp [hoff]

/-- The controlled-NOT is `(1 + Z_c + X_t − Z_c X_t)/2`. -/
theorem cnot_eq {c t : ι} (hct : c ≠ t) :
    Clifford.cnot c t = (1 / 2 : ℂ) • (1 + toMatrix (Z c) + toMatrix (X t) -
      toMatrix (Z c) * toMatrix (X t)) := by
  ext t' s
  have hZX : (toMatrix (Z c) * toMatrix (X t)) t' s =
      (-1 : ℂ) ^ (t' c).val * (if t' = s + Pi.single t 1 then 1 else 0) := by
    rw [Matrix.mul_apply]
    simp only [toMatrix_Z_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, toMatrix_X_apply]
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, hZX,
    toMatrix_X_apply, toMatrix_Z_apply, Matrix.one_apply, Clifford.cnot, Matrix.of_apply]
  have hupd : Function.update s t (s t + s c) = s + Pi.single t (s c) := by
    ext i; by_cases hi : i = t
    · subst hi; simp
    · simp [hi]
  rw [hupd]
  have hne : s ≠ s + Pi.single t 1 := fun h ↦ by
    have := congrFun h t
    simp at this
  rcases F2.eq_zero_or_eq_one (s c) with hs | hs
  · rw [hs, Pi.single_zero, add_zero]
    by_cases h1 : t' = s
    · subst h1
      simp [hne, hs]
      norm_num
    · by_cases h2 : t' = s + Pi.single t 1
      · subst h2
        simp [h1, Pi.single_eq_of_ne hct, hs]
      · simp [h1, h2]
  · rw [hs]
    by_cases h1 : t' = s
    · subst h1
      simp [hne, hs, show (1 : F2).val = 1 from rfl]
    · by_cases h2 : t' = s + Pi.single t 1
      · subst h2
        simp [h1, Pi.single_eq_of_ne hct, hs, show (1 : F2).val = 1 from rfl]
        norm_num
      · simp [h1, h2]

/-- The phase-and-π/4-rotation form of a unitary: `c · ∏_j (P_j)_{π/4}` for Hermitian Pauli
operators `P_j`. -/
def IsPhaseRotProd (V : Mat) : Prop :=
  ∃ (c : ℂ) (l : List (Pauli ι)), (∀ P ∈ l, P.IsHermitian) ∧
    V = c • (l.map fun P ↦ rot (Real.pi / 4) (toMatrix P)).prod

theorem isPhaseRotProd_mul {V W : Mat} (hV : IsPhaseRotProd V) (hW : IsPhaseRotProd W) :
    IsPhaseRotProd (V * W) := by
  obtain ⟨c, l, hl, rfl⟩ := hV
  obtain ⟨c', l', hl', rfl⟩ := hW
  refine ⟨c * c', l ++ l', fun P hP ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hP with h | h
    · exact hl P h
    · exact hl' P h
  · rw [List.map_append, List.prod_append, smul_mul_smul_comm]

omit [DecidableEq ι] in
theorem isHermitian_neg {P : Pauli ι} (hP : P.IsHermitian) : (-P).IsHermitian := by
  classical
  rw [GenPauli.isHermitian_iff_mul_self] at hP ⊢
  apply toMatrix_injective
  rw [map_mul, toMatrix_neg, neg_mul_neg, ← map_mul, hP]

theorem star_rot_toMatrix {P : Pauli ι} (hP : P.IsHermitian) (φ : ℝ) :
    star (rot φ (toMatrix P)) = rot φ (toMatrix (-P)) := by
  have hh : (toMatrix P)ᴴ = toMatrix P := (isHermitian_toMatrix_iff.mpr hP).eq
  rw [toMatrix_neg, ← rot_neg_eq, star_eq_conjTranspose]
  simp only [rot, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hh, Real.sin_neg,
    Real.cos_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem isPhaseRotProd_star {V : Mat} (hV : IsPhaseRotProd V) : IsPhaseRotProd (star V) := by
  obtain ⟨c, l, hl, rfl⟩ := hV
  induction l generalizing c with
  | nil => exact ⟨star c, [], by simp, by simp⟩
  | cons P l ih =>
    obtain ⟨c', l', hl', h⟩ := ih 1 fun Q hQ ↦ hl Q (List.mem_cons_of_mem _ hQ)
    refine ⟨star c * c', l' ++ [-P], fun Q hQ ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hQ with h | h
      · exact hl' Q h
      · rw [List.mem_singleton.mp h]; exact isHermitian_neg (hl P List.mem_cons_self)
    · rw [List.map_cons, List.prod_cons, star_smul, star_mul, ← one_smul ℂ (List.prod _), h,
        star_rot_toMatrix (hl P List.mem_cons_self), List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, smul_mul_assoc, smul_smul]

/-- **Every Clifford unitary is a product of π/4 Pauli product rotations up to a phase**
(Litinski, arXiv:1808.02892v3, §2: "Clifford gates are π/4 rotations"). The proof writes the
generators as rotations: `R_{π/4} = Z_{π/4}`, `H = i Z_{π/4} X_{π/4} Z_{π/4}`
(`smul_rot_mul_rot_mul_rot`) and `CNOT = e^{iπ/4} (Z_c)_{π/4} (X_t)_{π/4} (−Z_c X_t)_{π/4}`
(`half_eq_exp_smul_rot`), and uses Theorem 6.8 of Gottesman
(`Clifford.exists_smul_mem_closure_gateSet`). -/
theorem exists_eq_smul_prod_rot (U : Clifford ι) :
    ∃ (c : ℂ) (l : List (Pauli ι)), (∀ P ∈ l, P.IsHermitian) ∧
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Mat) =
        c • (l.map fun P ↦ rot (Real.pi / 4) (toMatrix P)).prod := by
  have key : ∀ W ∈ Subgroup.closure (Clifford.gateSet ι), IsPhaseRotProd (W : Mat) := by
    intro W hW
    induction hW using Subgroup.closure_induction with
    | mem W hW =>
      rcases hW with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨a, b, hab, hj⟩
      · refine ⟨Complex.I, [Z j, X j, Z j], by simp [isHermitian_Z, isHermitian_X], ?_⟩
        rw [hj, hadamard_eq, ← smul_rot_mul_rot_mul_rot (toMatrix_mul_self_of_isHermitian
          (isHermitian_Z j)) ?_]
        · simp [mul_assoc]
        · rw [← map_mul, ← map_mul, ← toMatrix_neg, X_mul_Z]
      · exact ⟨1, [Z j], by simp [isHermitian_Z], by
          rw [hj, Clifford.phaseGate, ← rot_toMatrix_Z]; simp⟩
      · refine ⟨Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I),
          [Z a, X b, -(Z a * X b)], ?_, ?_⟩
        · intro P hP
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl
          · exact isHermitian_Z a
          · exact isHermitian_X b
          · exact isHermitian_neg ((isHermitian_Z a).mul (isHermitian_X b) (commute_Z_X hab))
        · rw [hj, cnot_eq hab, half_eq_exp_smul_rot (toMatrix_mul_self_of_isHermitian
            (isHermitian_Z a)) (toMatrix_mul_self_of_isHermitian (isHermitian_X b))
            ((commute_Z_X hab).map toMatrix).eq.symm]
          simp [toMatrix_neg, mul_assoc]
    | one => exact ⟨1, [], by simp, by simp⟩
    | mul W W' _ _ hW hW' => exact isPhaseRotProd_mul hW hW'
    | inv W _ hW => exact isPhaseRotProd_star hW
  obtain ⟨c, V, hV, hU⟩ := Clifford.exists_smul_mem_closure_gateSet U
  obtain ⟨c', l, hl, h⟩ := key V hV
  exact ⟨c * c', l, hl, by rw [hU, h, smul_smul]⟩

end PauliCliffordRotations

end LitinskiNormalForm
