/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.BasisMap
import FTQCLean.Clifford.Matrix.GateMatrices
import FTQCLean.Clifford.Matrix.Group
import FTQCLean.Clifford.Circuit

/-!
# The action of the standard Clifford gates on Pauli matrices

The Hadamard gate, the rotations `R_θ = diag(e^{-iθ}, e^{iθ})` with the phase gate `R_{π/4}`,
the controlled-NOT, the controlled-`Z` and the swap, whose matrices on the register `ι → F2` and
unitarity are in `FTQCLean.Clifford.Matrix.GateMatrices`, act on the Pauli group under
conjugation by the automorphisms of `FTQCLean.Clifford.Gate`. It follows that the matrix of a
circuit of these gates conjugates Pauli matrices as the circuit maps Pauli operators.

Phases. The book's phase gate is `R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4})`, of determinant one; the
gate `diag(1, i)` common elsewhere is `e^{iπ/4} R_{π/4}`. The two have the same action on the
Pauli group. The scalar matrices that products of the gates produce are computed in
`FTQCLean.Clifford.Matrix.Generation`.

Source: Gottesman, Section 6.1.3.

## Main definitions

* `CliffordGate.toMatrix`, `CliffordCircuit.toMatrix`: the matrix of an elementary gate and of
  a circuit.

## Main statements

* `Clifford.hadamard_mul_toMatrix`, `Clifford.phaseGate_mul_toMatrix`,
  `Clifford.cnot_mul_toMatrix`, `Clifford.cz_mul_toMatrix`: the conjugation tables
  (eqs. (6.6), (6.9), (6.12)).
* `Clifford.cz_eq`, `Clifford.swap_eq`: eqs. (6.17) and (6.20) as identities of matrices.
* `CliffordCircuit.toMatrix_mul_toMatrix`: a circuit conjugates the matrix of `P` to the matrix
  of `C.apply P` (Procedure 6.2 against the matrix semantics).
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The conjugation tables -/

private theorem cnot_eq_permMat (c t : ι) : cnot c t = permMat (F2.cnotMap c t) := rfl

private theorem mul_toMatrix_of_generators {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) (φ : PauliAut ι)
    (hX : ∀ i, U * toMatrix (X i) = toMatrix (φ (X i)) * U)
    (hZ : ∀ i, U * toMatrix (Z i) = toMatrix (φ (Z i)) * U) (P : Pauli ι) :
    U * toMatrix P = toMatrix (φ P) * U := by
  have hU1 : U * Uᴴ = 1 := mul_conjTranspose_self ⟨U, hU⟩
  have hU2 : Uᴴ * U = 1 := conjTranspose_mul_self ⟨U, hU⟩
  let f : Pauli ι →* Matrix (ι → F2) (ι → F2) ℂ :=
    { toFun := fun Q => U * toMatrix Q * Uᴴ
      map_one' := by simp [hU1]
      map_mul' := fun Q R => by
        simp only [map_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ, hU2, Matrix.one_mul] }
  let g : Pauli ι →* Matrix (ι → F2) (ι → F2) ℂ :=
    toMatrix.comp (PauliAut.toMulAut φ).toMonoidHom
  have hfg : f = g := Pauli.hom_ext
    (by
      change U * toMatrix (scalar 1) * Uᴴ = toMatrix (φ (scalar 1))
      rw [PauliAut.apply_scalar, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hU1])
    (fun i => by
      change U * toMatrix (X i) * Uᴴ = toMatrix (φ (X i))
      rw [hX i, Matrix.mul_assoc, hU1, Matrix.mul_one])
    (fun i => by
      change U * toMatrix (Z i) * Uᴴ = toMatrix (φ (Z i))
      rw [hZ i, Matrix.mul_assoc, hU1, Matrix.mul_one])
  have hP : U * toMatrix P * Uᴴ = toMatrix (φ P) := DFunLike.congr_fun hfg P
  calc U * toMatrix P = U * toMatrix P * (Uᴴ * U) := by rw [hU2, Matrix.mul_one]
    _ = (U * toMatrix P * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    _ = toMatrix (φ P) * U := by rw [hP]

private theorem toMatrix_X_eq_onSite (j : ι) :
    toMatrix (X j) = Qubit.onSite j Universality.pauliX := by
  ext t s
  rw [toMatrix_X_apply, Qubit.onSite_apply]
  simp only [Qubit.eq_add_single_iff j, Universality.pauliX, Matrix.of_apply]
  split_ifs <;> simp_all

theorem toMatrix_Z_eq_onSite (j : ι) :
    toMatrix (Z j) = Qubit.onSite j Universality.pauliZ := by
  ext t s
  rw [toMatrix_Z_apply, Qubit.onSite_apply]
  have h : t = s ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j := by
    constructor
    · intro ht; exact ⟨fun i _ => congrFun ht i, congrFun ht j⟩
    · rintro ⟨hne, hj⟩; ext i; by_cases hi : i = j <;> simp_all
  simp only [h, Universality.pauliZ, Matrix.diagonal_apply]
  split_ifs <;> simp_all

private theorem toMatrix_Y_eq_onSite (j : ι) :
    toMatrix (Y j) = Qubit.onSite j Universality.pauliY := by
  ext t s
  rw [toMatrix_Y_apply, Qubit.onSite_apply]
  simp only [Qubit.eq_add_single_iff j, Universality.pauliY, Matrix.of_apply]
  split_ifs <;> simp_all

/-- The Hadamard gate conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.hadamard j P`: `H X H† = Z`, `H Z H† = X`, `H Y H† = -Y` (Gottesman, eq. (6.6),
p. 89). -/
theorem hadamard_mul_toMatrix (j : ι) (P : Pauli ι) :
    hadamard j * toMatrix P = toMatrix (PauliAut.hadamard j P) * hadamard j := by
  refine mul_toMatrix_of_generators (hadamard_mem_unitaryGroup j) (PauliAut.hadamard j)
    (fun i => ?_) (fun i => ?_) P
  · by_cases hij : i = j
    · subst hij
      rw [PauliAut.hadamard_X, hadamard, toMatrix_X_eq_onSite, toMatrix_Z_eq_onSite,
        Qubit.onSite_mul, Qubit.onSite_mul]
      congr 1
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply, F2.sum_eq, F2.sum_eq]
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
        simp [Qubit.hadamard, Universality.pauliX, Universality.pauliZ,
          show (1 : F2).val = 1 from rfl,
          show (1 : F2) + 1 = 0 by decide]
    · rw [PauliAut.hadamard_apply_of_eq_zero j (by simp [hij]) (by simp), hadamard,
        toMatrix_X_eq_onSite, Qubit.onSite_mul_comm (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij
      rw [PauliAut.hadamard_Z, hadamard, toMatrix_Z_eq_onSite, toMatrix_X_eq_onSite,
        Qubit.onSite_mul, Qubit.onSite_mul]
      congr 1
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply, F2.sum_eq, F2.sum_eq]
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
        simp [Qubit.hadamard, Universality.pauliX, Universality.pauliZ,
          show (1 : F2).val = 1 from rfl,
          show (1 : F2) + 1 = 0 by decide]
    · rw [PauliAut.hadamard_apply_of_eq_zero j (by simp) (by simp [hij]), hadamard,
        toMatrix_Z_eq_onSite, Qubit.onSite_mul_comm (Ne.symm hij)]

/-- The phase gate conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.phaseGate j P`: `R X R† = Y`, `R Y R† = -X`, `R Z R† = Z` for `R = R_{π/4}`
(Gottesman, eq. (6.9), p. 89). -/
theorem phaseGate_mul_toMatrix (j : ι) (P : Pauli ι) :
    phaseGate j * toMatrix P = toMatrix (PauliAut.phaseGate j P) * phaseGate j := by
  refine mul_toMatrix_of_generators (rot_mem_unitaryGroup _ j) (PauliAut.phaseGate j)
    (fun i => ?_) (fun i => ?_) P
  · by_cases hij : i = j
    · subst hij
      rw [PauliAut.phaseGate_X, rot, toMatrix_X_eq_onSite, toMatrix_Y_eq_onSite,
        Qubit.onSite_mul, Qubit.onSite_mul]
      congr 1
      have hI : Complex.I = Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I]
        simp
      have hnegI : -Complex.I = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I]
        simp
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply, F2.sum_eq, F2.sum_eq]
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · simp [Qubit.rot, Universality.pauliX, Universality.pauliY, show (1 : F2) + 1 = 0 by decide]
      · simp only [Qubit.rot, Universality.pauliX, Universality.pauliY, Matrix.diagonal_apply,
          Matrix.of_apply,
          show (1 : F2) + 1 = 0 by decide, zero_add, show (0 : F2).val = 0 from rfl,
          show (1 : F2).val = 1 from rfl, pow_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
          neg_mul, one_mul, zero_ne_one, ↓reduceIte, mul_zero, add_zero, one_ne_zero]
        rw [mul_one, mul_neg_one, hnegI, ← Complex.exp_add]
        exact congrArg Complex.exp (by push_cast; ring)
      · simp only [Qubit.rot, Universality.pauliX, Universality.pauliY, Matrix.diagonal_apply,
          Matrix.of_apply,
          show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, zero_add, pow_zero,
          pow_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, mul_one, one_mul, neg_mul,
          one_ne_zero, ↓reduceIte, mul_zero, add_zero, zero_ne_one]
        calc Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)
            = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I +
                -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) :=
              congrArg Complex.exp (by push_cast; ring)
          _ = Complex.I * Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
                rw [Complex.exp_add, ← hI]
      · simp [Qubit.rot, Universality.pauliX, Universality.pauliY, show (1 : F2) + 1 = 0 by decide]
    · rw [PauliAut.phaseGate_apply_of_eq_zero j (by simp [hij]), rot,
        toMatrix_X_eq_onSite, Qubit.onSite_mul_comm (Ne.symm hij)]
  · by_cases hij : i = j
    · subst hij
      rw [PauliAut.phaseGate_Z, rot, toMatrix_Z_eq_onSite,
        Qubit.onSite_mul, Qubit.onSite_mul]
      congr 1
      rw [Qubit.rot, Universality.pauliZ, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _
    · rw [PauliAut.phaseGate_apply_of_eq_zero j (by simp), rot,
        toMatrix_Z_eq_onSite, Qubit.onSite_mul_comm (Ne.symm hij)]

/-- The controlled-NOT conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.cnot c t h P`: `X ⊗ I ↦ X ⊗ X`, `I ⊗ X ↦ I ⊗ X`, `Z ⊗ I ↦ Z ⊗ I`, `I ⊗ Z ↦ Z ⊗ Z`
(Gottesman, eq. (6.12), p. 89). -/
theorem cnot_mul_toMatrix (c t : ι) (h : c ≠ t) (P : Pauli ι) :
    cnot c t * toMatrix P = toMatrix (PauliAut.cnot c t h P) * cnot c t :=
  permMat_mul_toMatrix (F2.cnotMap_cnotMap h) _ (fun _ => rfl) (fun _ => rfl) P

/-- The controlled-NOT gate on distinct qubits belongs to the Clifford group. -/
theorem cnot_mem_clifford {c t : ι} (h : c ≠ t) :
    (⟨cnot c t, cnot_mem_unitaryGroup h⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq (cnot_mem_unitaryGroup h) (PauliAut.cnot c t h)
    (cnot_mul_toMatrix c t h)).1

private theorem neg_one_pow_mul_val (u v : F2) :
    (-1 : ℂ) ^ (u.val * v.val) = phaseChar (F2.toPhase (u * v)) := by
  rw [phaseChar_toPhase]
  rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl]

/-- The controlled-`Z` conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.cz a b h P`: `X ⊗ I ↦ X ⊗ Z`, `I ⊗ X ↦ Z ⊗ X`, and the `Z` operators are fixed
(Gottesman, eq. (6.18), p. 90). -/
theorem cz_mul_toMatrix (a b : ι) (h : a ≠ b) (P : Pauli ι) :
    cz a b * toMatrix P = toMatrix (PauliAut.cz a b h P) * cz a b := by
  ext t s
  rw [cz, Matrix.diagonal_mul, Matrix.mul_diagonal, PauliAut.cz_apply, toMatrix_apply,
    toMatrix_apply]
  change (-1 : ℂ) ^ ((t a).val * (t b).val) *
      (if t = s + P.x then Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.z ⬝ᵥ s).val else 0) =
    (if t = s + P.x then Complex.I ^ (P.phase + F2.toPhase (P.x a * P.x b)).val *
      (-1 : ℂ) ^ ((czFun a b P).z ⬝ᵥ s).val else 0) * (-1 : ℂ) ^ ((s a).val * (s b).val)
  split_ifs with ht
  · subst ht
    have hdot : (czFun a b P).z ⬝ᵥ s = P.z ⬝ᵥ s + P.x b * s a + P.x a * s b := by
      have hu : Function.update (Function.update P.z a (P.z a + P.x b)) b (P.z b + P.x a) =
          P.z + Pi.single a (P.x b) + Pi.single b (P.x a) := by
        ext i
        by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [h.symm]
      change Function.update (Function.update P.z a (P.z a + P.x b)) b (P.z b + P.x a) ⬝ᵥ s = _
      rw [hu, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct]
    rw [hdot, neg_one_pow_mul_val, neg_one_pow_mul_val, ← phaseChar_apply, ← phaseChar_apply,
      ← phaseChar_toPhase, ← phaseChar_toPhase, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Pi.add_apply, add_mul, mul_add, map_add]
    rw [mul_comm (s a) (P.x b), mul_comm (P.x a) (s b)]
    abel
  · simp

/-! ### Relations between the gates -/

/-- The controlled-`Z` is the controlled-NOT conjugated by a Hadamard gate on the target, as
matrices and with no phase (Gottesman, eq. (6.17), p. 90). -/
theorem cz_eq (a b : ι) (h : a ≠ b) : cz a b = hadamard b * cnot a b * hadamard b := by
  ext t s
  rw [cz, Matrix.diagonal_apply, Matrix.mul_apply]
  have hsum : ∑ u : ι → F2, (hadamard b * cnot a b) t u * hadamard b u s =
      (hadamard b * cnot a b) t (Function.update s b 0) * hadamard b (Function.update s b 0) s +
      (hadamard b * cnot a b) t (Function.update s b 1) * hadamard b (Function.update s b 1) s := by
    refine Finset.sum_eq_add (Function.update s b 0) (Function.update s b 1) ?_ ?_ ?_ ?_
    · intro heq
      have := congrFun heq b
      simp at this
    · rintro u _ ⟨h0, h1⟩
      suffices hadamard b u s = 0 by rw [this, mul_zero]
      rw [hadamard, Qubit.onSite_apply]
      have hnot : ¬ ∀ i ≠ b, u i = s i := by
        intro hu
        have hup : u = Function.update s b (u b) := by
          ext i
          by_cases hi : i = b
          · subst hi; simp
          · simp [hi, hu i hi]
        rcases F2.eq_zero_or_eq_one (u b) with h' | h'
        · exact h0 (hup.trans (by rw [h']))
        · exact h1 (hup.trans (by rw [h']))
      simp [hnot]
    · intro habs; exact absurd (Finset.mem_univ _) habs
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hsum, cnot_eq_permMat, mul_permMat_apply, mul_permMat_apply]
  have hcnot : ∀ x : F2,
      F2.cnotMap a b (Function.update s b x) = Function.update s b (x + s a) := by
    intro x
    simp [F2.cnotMap, Function.update_of_ne h]
  rw [hcnot 0, hcnot 1]
  have hH_upd : ∀ x : F2,
      hadamard b (Function.update s b x) s = Qubit.hadamard x (s b) := fun x => by
    rw [hadamard, Qubit.onSite_apply, Function.update_self]
    exact ite_eq_left fun i hi => by simp [hi]
  rw [hH_upd 0, hH_upd 1]
  by_cases hne : ∀ i ≠ b, t i = s i
  · have hH_t : ∀ x : F2,
        hadamard b t (Function.update s b x) = Qubit.hadamard (t b) x := fun x => by
      rw [hadamard, Qubit.onSite_apply, Function.update_self]
      exact ite_eq_left fun i hi => by simp [hi, hne i hi]
    have hts : t = s ↔ t b = s b := by
      constructor
      · intro heq; rw [heq]
      · intro hb; ext i; by_cases hi : i = b <;> simp_all
    have hta : t a = s a := hne a h
    rw [hH_t, hH_t]
    simp only [hts, hta, Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hfac : ∀ x y z w : ℂ,
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * x) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * y) +
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * w) =
        (2 : ℂ)⁻¹ * (x * y + z * w) := by
      intro x y z w
      calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * x) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * y) +
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * w)
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (x * y + z * w) := by
              ring
        _ = (2 : ℂ)⁻¹ * (x * y + z * w) := by rw [inv_sqrt_two_mul_self]
    rw [hfac]
    generalize t b = tb; generalize s a = sa; generalize s b = sb
    rcases F2.eq_zero_or_eq_one tb with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one sa with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one sb with rfl | rfl <;>
      simp [show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 by decide] <;>
      norm_num
  · have hH_t : ∀ x : F2, hadamard b t (Function.update s b x) = 0 := fun x => by
      rw [hadamard, Qubit.onSite_apply]
      exact ite_eq_right fun h' => hne fun i hi => by simpa [hi] using h' i hi
    have hts : t ≠ s := fun heq => hne fun i _ => congrFun heq i
    rw [hH_t, hH_t]
    simp [hts]

/-- The swap is a product of three controlled-NOT gates with alternating directions, as matrices
(Gottesman, eq. (6.20), p. 90). -/
theorem swap_eq (a b : ι) (h : a ≠ b) : swap a b = cnot a b * cnot b a * cnot a b := by
  rw [cnot_eq_permMat, cnot_eq_permMat, permMat_mul_permMat, permMat_mul_permMat]
  have h2 : ∀ x y : F2, x + y + y = x ∧ y + x + y = x ∧ x + (y + x) = y := by decide
  refine congrArg permMat (funext fun s => funext fun i => ?_)
  by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp_all [F2.cnotMap, Equiv.swap_apply_of_ne_of_ne, h.symm]

end Clifford

/-! ### Matrices of elementary gates and of circuits -/

namespace CliffordGate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of an elementary Clifford gate. -/
noncomputable def toMatrix : CliffordGate ι → Matrix (ι → F2) (ι → F2) ℂ
  | H j => Clifford.hadamard j
  | S j => Clifford.phaseGate j
  | CNOT c t _ => Clifford.cnot c t
  | CZ a b _ => Clifford.cz a b
  | pauli Q => Pauli.toMatrix Q

theorem toMatrix_mem_unitaryGroup (g : CliffordGate ι) :
    g.toMatrix ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  cases g with
  | H j => exact Clifford.hadamard_mem_unitaryGroup j
  | S j => exact Clifford.rot_mem_unitaryGroup _ j
  | CNOT c t h => exact Clifford.cnot_mem_unitaryGroup h
  | CZ a b h => exact Clifford.cz_mem_unitaryGroup a b
  | pauli Q => exact Pauli.toMatrix_mem_unitaryGroup Q

/-- An elementary gate conjugates the matrix of a Pauli operator `P` to the matrix of
`g.apply P` (Gottesman, Section 6.1.3). -/
theorem toMatrix_mul_toMatrix (g : CliffordGate ι) (P : Pauli ι) :
    g.toMatrix * Pauli.toMatrix P = Pauli.toMatrix (g.apply P) * g.toMatrix := by
  cases g with
  | H j => exact Clifford.hadamard_mul_toMatrix j P
  | S j => exact Clifford.phaseGate_mul_toMatrix j P
  | CNOT c t h => exact Clifford.cnot_mul_toMatrix c t h P
  | CZ a b h => exact Clifford.cz_mul_toMatrix a b h P
  | pauli Q =>
    change Pauli.toMatrix Q * Pauli.toMatrix P = Pauli.toMatrix (Q * P * Q⁻¹) * Pauli.toMatrix Q
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]

end CliffordGate

/-- The one-qubit Weyl matrix `X^x Z^z`, which sends `|s⟩` to `(-1)^{z s} |s + x⟩`. -/
def xzMat (x z : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + x then (-1) ^ (z * s).val else 0

theorem xzMat_apply (x z t s : F2) :
    xzMat x z t s = if t = s + x then (-1) ^ (z * s).val else 0 := rfl

theorem conjTranspose_xzMat_mul_self (x z : F2) : (xzMat x z)ᴴ * xzMat x z = 1 := by
  ext s s'
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> rcases F2.eq_zero_or_eq_one s' with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl
      <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, xzMat, (F2.add_self 1), (ZMod.val_one 2)]

theorem xzMat_mem_unitaryGroup (x z : F2) : xzMat x z ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact conjTranspose_xzMat_mul_self x z

namespace CliffordCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a circuit of elementary gates: the product of the matrices of its gates, the
first gate rightmost (Gottesman, Procedure 6.2, p. 94: `U = U_m ⋯ U_1`). -/
noncomputable def toMatrix : CliffordCircuit ι → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | g :: C => toMatrix C * g.toMatrix

theorem toMatrix_mem_unitaryGroup (C : CliffordCircuit ι) :
    toMatrix C ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  induction C with
  | nil => exact one_mem _
  | cons g C ih => exact mul_mem ih g.toMatrix_mem_unitaryGroup

/-- The matrix of a concatenation of circuits: the second circuit acts last. -/
theorem toMatrix_append (C C' : CliffordCircuit ι) :
    toMatrix (C ++ C') = toMatrix C' * toMatrix C := by
  induction C with
  | nil => simp [toMatrix]
  | cons g C ih => simp only [List.cons_append, toMatrix, ih, Matrix.mul_assoc]

/-- The simulation of a circuit of Clifford gates on Pauli operators is correct: the matrix of
the circuit conjugates the matrix of `P` to the matrix of `C.apply P` (Gottesman, Procedure 6.2,
p. 94). -/
theorem toMatrix_mul_toMatrix (C : CliffordCircuit ι) (P : Pauli ι) :
    toMatrix C * Pauli.toMatrix P = Pauli.toMatrix (C.apply P) * toMatrix C := by
  induction C generalizing P with
  | nil => simp [toMatrix, apply]
  | cons g C ih =>
    change toMatrix C * g.toMatrix * Pauli.toMatrix P =
      Pauli.toMatrix (apply C (g.apply P)) * (toMatrix C * g.toMatrix)
    rw [Matrix.mul_assoc, g.toMatrix_mul_toMatrix, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

end CliffordCircuit
