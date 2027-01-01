/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.StarDotProduct
import FTQCLean.Pauli.Hermitian
import FTQCLean.Pauli.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The Pauli matrices of qubits

`Pauli.toMatrix` is the representation of the Pauli group on qubits on the functions on bit
strings `ι → F2`, with the phase `k : ZMod 4` going to `i^k`: the element `i^k X^x Z^z` sends the
basis vector `|s⟩` to `i^k (-1)^(z · s) |s + x⟩`. On one qubit `X`, `Y`, `Z` are the Pauli
matrices. It is the instance `GenPauli.toMatrix Pauli.phaseChar` of the general representation,
so the statements of `FTQCLean.Pauli.Matrix.Basic`, `FTQCLean.Pauli.Matrix.Trace` and
`FTQCLean.Pauli.Matrix.Tensor` apply to it as they stand; this file records the forms special to
qubits. These are the bridge theorems between the Pauli group and operators on the Hilbert space
of the qubits.

Source: Gottesman, Section 3.1 (eq. (3.1), Definitions 3.1, 3.2, eqs. (3.2)-(3.4) and the
properties listed on pp. 45-46), Section 3.2 (eq. (3.13)).

## Main definitions

* `Pauli.phaseChar`: the character `k ↦ i^k` of `ZMod 4`.
* `Pauli.toMatrix`: the representation.
* `Pauli.matrixBasis`: the Hermitian Pauli matrices as a basis of the matrix algebra.

## Main statements

* `Pauli.toMatrix_apply`, `Pauli.toMatrix_X_apply`, `Pauli.toMatrix_Y_apply`,
  `Pauli.toMatrix_Z_apply`: the entries.
* `Pauli.toMatrix_injective`, `Pauli.toMatrix_mem_unitaryGroup`, `Pauli.conjTranspose_toMatrix`.
* `Pauli.isHermitian_toMatrix_iff`: the Hermitian elements are those with Hermitian matrix.
* `Pauli.toMatrix_mul_eq_iff`, `Pauli.toMatrix_mul_eq_neg_iff`: commutation and anticommutation.
* `Pauli.trace_toMatrix`: the trace of a Pauli matrix.
* `Pauli.trace_toMatrix_herm_mul`: orthogonality of the Hermitian Pauli matrices.
-/

open Matrix

/-- The square root of two is nonzero as a complex number. -/
theorem Complex.ofReal_sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

theorem Complex.star_I_pow_mul_self (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
    one_pow]

theorem ZMod.natCast_ne_zero_of_lt {N n : ℕ} (h0 : 0 < n) (hn : n < N) : (n : ZMod N) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

namespace F2

/-- A sign has modulus one. -/
theorem norm_sign (a : F2) : ‖sign ℂ a‖ = 1 := by
  simp [sign]

/-- A sign has squared modulus one. -/
@[simp] theorem normSq_sign (a : F2) : Complex.normSq (sign ℂ a) = 1 := by
  simp [sign]

end F2

namespace Pauli

/-- The character `k ↦ i^k` of the phases `ZMod 4`. -/
noncomputable def phaseChar : AddChar (ZMod 4) ℂ :=
  AddChar.zmodChar 4 (ζ := Complex.I) Complex.I_pow_four

theorem phaseChar_apply (k : ZMod 4) : phaseChar k = Complex.I ^ k.val := rfl

theorem normSq_phaseChar (a : ZMod 4) : Complex.normSq (phaseChar a) = 1 := by
  rw [phaseChar_apply, map_pow, Complex.normSq_I, one_pow]

@[simp] theorem phaseChar_one : phaseChar 1 = Complex.I := by
  rw [phaseChar_apply, show (1 : ZMod 4).val = 1 from rfl, pow_one]

/-- The phase `2` goes to `-1`. -/
@[simp] theorem phaseChar_two : phaseChar 2 = -1 := by
  rw [phaseChar_apply, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]

/-- The phase `3` goes to `-i`. -/
theorem phaseChar_three : phaseChar 3 = -Complex.I := by
  rw [phaseChar_apply, show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three]

/-- The sign `(-1)^a` of a bit is the phase `i^(2a)`. -/
theorem phaseChar_toPhase (a : F2) : phaseChar (F2.toPhase a) = (-1) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2).val = 1 from rfl]

/-- The four phases go to four different complex numbers. -/
theorem phaseChar_injective : Function.Injective phaseChar := by
  have h4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  intro a b h
  rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | norm_num [phaseChar_three, Complex.ext_iff] at h

/-- The sign `(-1) ^ a`, as a complex number, determines the bit `a`. -/
theorem _root_.F2.neg_one_pow_val_injective {a b : F2}
    (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  rw [← phaseChar_toPhase, ← phaseChar_toPhase] at h
  exact F2.toPhase_injective (phaseChar_injective h)

/-- A sign `(-1) ^ n` has modulus one. -/
theorem _root_.Complex.star_neg_one_pow_mul_self (n : ℕ) :
    star ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Every fourth root of unity is a phase. -/
theorem exists_phaseChar_eq {c : ℂ} (hc : c ^ 4 = 1) : ∃ k : ZMod 4, phaseChar k = c := by
  obtain ⟨i, hi, rfl⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one hc
  exact ⟨i, by rw [phaseChar_apply, ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

/-- The sign character `a ↦ (-1)^a` of `F2` is primitive. -/
theorem isPrimitive_phaseChar_toPhase : (phaseChar.compAddMonoidHom F2.toPhase).IsPrimitive := by
  intro a ha h
  rw [F2.eq_one_of_ne_zero ha, AddChar.mulShift_one] at h
  have := DFunLike.congr_fun h 1
  rw [AddChar.compAddMonoidHom_apply, F2.toPhase_one, phaseChar_two, one_apply] at this
  norm_num at this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representation of the Pauli group on qubits, on the functions on bit strings:
`i^k X^x Z^z` goes to the matrix sending `|s⟩` to `i^k (-1)^(z · s) |s + x⟩` (Gottesman,
eq. (3.1), p. 44, and Definition 3.2, p. 45). -/
noncomputable abbrev toMatrix : Pauli ι →* Matrix (ι → F2) (ι → F2) ℂ :=
  GenPauli.toMatrix phaseChar

/-- The entries of the matrix of a Pauli operator. -/
theorem toMatrix_apply (P : Pauli ι) (t s : ι → F2) :
    toMatrix P t s =
      if t = s + P.x then Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ s).val else 0 := by
  rw [GenPauli.toMatrix_apply, phaseChar_apply, phaseChar_toPhase]

/-- `X` at the qubit `j` flips the bit `j` (Gottesman, eq. (3.1), p. 44). -/
theorem toMatrix_X_apply (j : ι) (t s : ι → F2) :
    toMatrix (X j) t s = if t = s + Pi.single j 1 then 1 else 0 := by
  simp [toMatrix_apply]

/-- `Z` at the qubit `j` multiplies by the sign of the bit `j` (Gottesman, eq. (3.1), p. 44). -/
theorem toMatrix_Z_apply (j : ι) (t s : ι → F2) :
    toMatrix (Z j) t s = if t = s then (-1) ^ (s j).val else 0 := by
  simp [toMatrix_apply, single_dotProduct]

/-- `Z` at the qubit `j` is the diagonal matrix of the signs of the bit `j`. -/
theorem toMatrix_Z_eq_diagonal (j : ι) :
    toMatrix (Z j) = Matrix.diagonal fun s : ι → F2 => (-1 : ℂ) ^ (s j).val := by
  ext t s
  rw [toMatrix_Z_apply, Matrix.diagonal_apply]
  by_cases h : t = s
  · subst h; simp
  · simp [h]

/-- `Y` at the qubit `j` flips the bit `j` and multiplies by `i` times its sign: it sends `|0⟩`
to `i |1⟩` and `|1⟩` to `-i |0⟩` (Gottesman, eq. (3.1), p. 44). -/
theorem toMatrix_Y_apply (j : ι) (t s : ι → F2) :
    toMatrix (Y j) t s = if t = s + Pi.single j 1 then Complex.I * (-1) ^ (s j).val else 0 := by
  simp [toMatrix_apply, single_dotProduct, show (1 : ZMod 4).val = 1 from rfl]

/-- The action of a Pauli matrix on a state: `i^k X^x Z^z` sends the amplitude at `t + x` to `t`
with the sign `(-1)^(z · (t + x))`. -/
theorem toMatrix_mulVec_apply (P : Pauli ι) (ψ : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix P *ᵥ ψ) t =
      Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.z ⬝ᵥ (t + P.x)).val * ψ (t + P.x) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (t + P.x)]
  · rw [toMatrix_apply, F2.vec_add_add_cancel, ite_eq_left rfl]
  · intro s _ hs
    rw [toMatrix_apply, ite_eq_right fun h => hs (by rw [h, F2.vec_add_add_cancel]), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `Z` at qubit `j` acts on a vector by the sign of the bit `j`. -/
theorem toMatrix_Z_mulVec_apply (j : ι) (v : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix (Z j) *ᵥ v) t = (-1) ^ (t j).val * v t := by
  rw [toMatrix_mulVec_apply]
  simp [single_dotProduct]

/-- `X^a` sends the amplitude of `|v⟩` to `|v + a⟩`. -/
theorem toMatrix_ofX_mulVec (a : ι → F2) (ψ : (ι → F2) → ℂ) :
    toMatrix (ofX a) *ᵥ ψ = fun v => ψ (v + a) := by
  ext v
  simp [toMatrix_mulVec_apply]

/-- `Z^b` multiplies the amplitude of `|v⟩` by `(-1)^{b · v}`. -/
theorem toMatrix_ofZ_mulVec (b : ι → F2) (ψ : (ι → F2) → ℂ) :
    toMatrix (ofZ b) *ᵥ ψ = fun v => (-1 : ℂ) ^ (b ⬝ᵥ v).val * ψ v := by
  ext v
  simp [toMatrix_mulVec_apply]

theorem toMatrix_ofX_mulVec_apply (a : ι → F2) (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    (toMatrix (ofX a) *ᵥ ψ) v = ψ (v + a) := by
  rw [toMatrix_ofX_mulVec]

theorem toMatrix_ofZ_mulVec_apply (b : ι → F2) (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    (toMatrix (ofZ b) *ᵥ ψ) v = (-1 : ℂ) ^ (b ⬝ᵥ v).val * ψ v := by
  rw [toMatrix_ofZ_mulVec]

/-- The phase `i^k` goes to the scalar matrix `i^k`. -/
theorem toMatrix_scalar (k : ZMod 4) :
    toMatrix (scalar k : Pauli ι) = Complex.I ^ k.val • (1 : Matrix (ι → F2) (ι → F2) ℂ) :=
  GenPauli.toMatrix_scalar phaseChar k

/-- The representation sends `-P` to the negative of the matrix of `P`. -/
theorem toMatrix_neg (P : Pauli ι) : toMatrix (-P) = -toMatrix P := by
  rw [GenPauli.neg_eq_scalar_mul, map_mul, toMatrix_scalar, show (2 : ZMod 4).val = 2 from rfl,
    Complex.I_sq, Matrix.smul_mul, Matrix.one_mul, neg_one_smul]

/-- The adjoint of a Pauli matrix is the matrix of the inverse. -/
theorem conjTranspose_toMatrix (P : Pauli ι) : (toMatrix P)ᴴ = toMatrix P⁻¹ :=
  GenPauli.conjTranspose_toMatrix phaseChar P

/-- Pauli matrices are unitary (Gottesman, p. 45). -/
theorem toMatrix_mem_unitaryGroup (P : Pauli ι) :
    toMatrix P ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  GenPauli.toMatrix_mem_unitaryGroup phaseChar P

/-- A Pauli operator preserves the squared norm. -/
theorem vecNormSq_toMatrix_mulVec (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    vecNormSq (toMatrix P *ᵥ ψ) = vecNormSq ψ :=
  vecNormSq_mulVec_of_mem_unitaryGroup (toMatrix_mem_unitaryGroup P) ψ

/-- The representation of the Pauli group on qubits is faithful. -/
theorem toMatrix_injective : Function.Injective (toMatrix : Pauli ι → _) :=
  GenPauli.toMatrix_injective phaseChar phaseChar_injective isPrimitive_phaseChar_toPhase

/-- An element of the Pauli group is Hermitian exactly when its matrix is Hermitian. -/
theorem isHermitian_toMatrix_iff {P : Pauli ι} : (toMatrix P).IsHermitian ↔ P.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_toMatrix, toMatrix_injective.eq_iff]
  rfl

/-- A Hermitian Pauli matrix squares to the identity, so its eigenvalues are `±1`.

**Book erratum:** the book says (p. 45) that every element of the Pauli group has eigenvalues
`±1`. This holds for the Hermitian elements only: `i X` has eigenvalues `±i`, and the phases
`± 1`, `± i` have a single eigenvalue each. -/
theorem toMatrix_mul_self_of_isHermitian {P : Pauli ι} (h : P.IsHermitian) :
    toMatrix P * toMatrix P = 1 := by
  rw [← map_mul, GenPauli.isHermitian_iff_mul_self.1 h, map_one]

omit [DecidableEq ι] in
/-- A `Z`-type Pauli operator is Hermitian. -/
theorem isHermitian_ofZ (z : ι → F2) : (ofZ z : Pauli ι).IsHermitian := by
  have h : z + z = 0 := funext fun i => CharTwo.add_self_eq_zero (z i)
  rw [GenPauli.isHermitian_iff_mul_self, ← GenPauli.ofZ_add, h, GenPauli.ofZ_zero]

/-- Two Pauli matrices commute exactly when the symplectic form of their vectors vanishes
(Gottesman, Proposition 3.14, p. 56). -/
theorem toMatrix_mul_eq_iff {P Q : Pauli ι} :
    toMatrix P * toMatrix Q = toMatrix Q * toMatrix P ↔ Symp.form P.toSymp Q.toSymp = 0 := by
  rw [← map_mul, ← map_mul, toMatrix_injective.eq_iff]
  exact commute_iff

/-- Pauli matrices with only `X` parts commute. -/
theorem commute_toMatrix_ofX_ofX (a a' : ι → F2) :
    Commute (toMatrix (ofX a : Pauli ι)) (toMatrix (ofX a')) :=
  (show Commute (ofX a : Pauli ι) (ofX a') by
    rw [Commute, SemiconjBy, ← GenPauli.ofX_add, ← GenPauli.ofX_add, add_comm]).map toMatrix

/-- Pauli matrices with only `Z` parts commute. -/
theorem commute_toMatrix_ofZ_ofZ (b b' : ι → F2) :
    Commute (toMatrix (ofZ b : Pauli ι)) (toMatrix (ofZ b')) :=
  (show Commute (ofZ b : Pauli ι) (ofZ b') by
    rw [Commute, SemiconjBy, ← GenPauli.ofZ_add, ← GenPauli.ofZ_add, add_comm]).map toMatrix

/-- Two Pauli matrices anticommute exactly when the symplectic form of their vectors is one
(Gottesman, Proposition 3.14, p. 56). -/
theorem toMatrix_mul_eq_neg_iff {P Q : Pauli ι} :
    toMatrix P * toMatrix Q = -(toMatrix Q * toMatrix P) ↔ Symp.form P.toSymp Q.toSymp = 1 := by
  rw [← map_mul, ← map_mul, ← toMatrix_neg, toMatrix_injective.eq_iff]
  exact mul_eq_neg_mul_iff

/-- The trace of a Pauli matrix is zero unless the operator is a phase `i^k`, in which case it
is `2^n i^k` (Gottesman, p. 49, below eq. (3.13)). -/
theorem trace_toMatrix (P : Pauli ι) :
    (toMatrix P).trace =
      if P.toSymp = 0 then (2 : ℂ) ^ Fintype.card ι * Complex.I ^ P.phase.val else 0 := by
  rw [GenPauli.trace_toMatrix phaseChar isPrimitive_phaseChar_toPhase, ZMod.card, phaseChar_apply]
  norm_num

/-- The matrix of `herm v` is Hermitian. -/
theorem isHermitian_toMatrix_herm (v : Symp ι F2) : (toMatrix (herm v)).IsHermitian :=
  isHermitian_toMatrix_iff.2 (isHermitian_herm v)

omit [DecidableEq ι] in
/-- The operator `herm v` is the phase `i ^ numY v` times the operator without phase above
`v`. -/
theorem herm_eq_scalar_mul_ofSymp (v : Symp ι F2) :
    herm v = scalar (numY v : ZMod 4) * ofSymp v := by
  rw [GenPauli.scalar_mul_eq]
  exact GenPauli.ext rfl rfl (add_zero _).symm

/-- The matrix of `herm v` is `i ^ numY v` times the matrix of the operator without phase
above `v`. -/
theorem toMatrix_herm (v : Symp ι F2) :
    toMatrix (herm v) = phaseChar (numY v : ZMod 4) • toMatrix (ofSymp v : Pauli ι) := by
  rw [herm_eq_scalar_mul_ofSymp, map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul]

/-- The Hermitian Pauli matrices are orthogonal for the trace inner product, each of squared
norm `2^n`. -/
theorem trace_toMatrix_herm_mul (v w : Symp ι F2) :
    (toMatrix (herm v) * toMatrix (herm w)).trace =
      if v = w then (2 : ℂ) ^ Fintype.card ι else 0 := by
  rw [← (isHermitian_toMatrix_herm v).eq,
    GenPauli.trace_conjTranspose_mul_toMatrix phaseChar isPrimitive_phaseChar_toPhase,
    toSymp_herm, toSymp_herm, ZMod.card]
  split_ifs with h
  · subst h
    simp
  · rfl

/-- Pairing a combination of Hermitian Pauli matrices with one of them by the trace reads off its
coefficient, times `2^n`. -/
theorem trace_toMatrix_herm_mul_sum_smul (g : Symp ι F2 → ℂ) (v : Symp ι F2) :
    (toMatrix (herm v) * ∑ w, g w • toMatrix (herm w)).trace =
      (2 : ℂ) ^ Fintype.card ι * g v := by
  simp [Matrix.mul_sum, Matrix.trace_sum, trace_toMatrix_herm_mul, mul_comm]

/-- The Hermitian Pauli matrices are linearly independent. -/
theorem linearIndependent_toMatrix_herm :
    LinearIndependent ℂ fun v : Symp ι F2 => toMatrix (herm v) := by
  convert (GenPauli.linearIndependent_toMatrix_ofSymp (φ := F2.toPhase) phaseChar
    isPrimitive_phaseChar_toPhase).units_smul
      (fun v : Symp ι F2 => Units.mk0 _ (GenPauli.addChar_ne_zero phaseChar (numY v : ZMod 4)))
    with v
  rw [toMatrix_herm]
  rfl

/-- The Hermitian Pauli matrices span all matrices: every operator on `n` qubits is a linear
combination of tensor products of `I`, `X`, `Y`, `Z` (Gottesman, p. 46; the ingredient of
Corollary 2.5, p. 27, for Pauli errors). -/
theorem span_range_toMatrix_herm :
    Submodule.span ℂ (Set.range fun v : Symp ι F2 => toMatrix (herm v)) = ⊤ := by
  refine linearIndependent_toMatrix_herm.span_eq_top_of_card_eq_finrank' ?_
  simp [Module.finrank_matrix, Fintype.card_sum, pow_add]

/-- The Hermitian Pauli matrices, the tensor products of `I`, `X`, `Y`, `Z`, as a basis of the
matrix algebra on `n` qubits, indexed by the binary symplectic space. -/
noncomputable def matrixBasis : Module.Basis (Symp ι F2) ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  Module.Basis.mk linearIndependent_toMatrix_herm span_range_toMatrix_herm.ge

@[simp] theorem matrixBasis_apply (v : Symp ι F2) :
    matrixBasis v = toMatrix (herm v) := by
  simp [matrixBasis]

/-- The Pauli expansion of a matrix on `n` qubits: the coefficient of the Hermitian Pauli
matrix `σ_v` is `tr (σ_v M) / 2^n`. -/
theorem eq_sum_trace_smul_toMatrix_herm (M : Matrix (ι → F2) (ι → F2) ℂ) :
    M = ∑ v : Symp ι F2,
      (((2 : ℂ) ^ Fintype.card ι)⁻¹ * (toMatrix (herm v) * M).trace) • toMatrix (herm v) := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (span_range_toMatrix_herm.ge (Submodule.mem_top (x := M)))
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [trace_toMatrix_herm_mul_sum_smul, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- A Pauli matrix times a nonzero matrix is nonzero. -/
theorem toMatrix_mul_ne_zero (π : Pauli ι) {M : Matrix (ι → F2) (ι → F2) ℂ} (hM : M ≠ 0) :
    toMatrix π * M ≠ 0 := fun h => hM (by
  have := congrArg (toMatrix π⁻¹ * ·) h
  simpa only [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
    Matrix.mul_zero] using this)

end Pauli
