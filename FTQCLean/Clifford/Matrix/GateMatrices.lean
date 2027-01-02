/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Quantum.Register.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The matrices of the standard gates

The Hadamard gate, the rotations `R_θ = diag(e^{-iθ}, e^{iθ})` with the phase gate `R_{π/4}`,
the controlled-NOT, the controlled-`Z` and the swap, as matrices on the register `ι → F2`, the
one-qubit Pauli matrices, and the unitarity of the gates. The action of the gates on the Pauli
group, and the matrices of Clifford circuits, are in `FTQCLean.Clifford.Matrix.Gates`.

The matrices are kept apart from their Clifford action so that modules which use only the
matrices (error channels, for instance) do not depend on the Clifford tableaux and circuits; see
`docs/build_cost_imports.md`.

Source: Gottesman, Section 6.1.3.

## Main definitions

* `Qubit.hadamard`, `Qubit.rot θ`: the one-qubit matrices; `Qubit.onSite j K`: a one-qubit
  matrix acting on qubit `j` of a register.
* `Clifford.hadamard j`, `Clifford.rot θ j`, `Clifford.phaseGate j`, `Clifford.cnot c t`,
  `Clifford.cz a b`, `Clifford.swap a b`: the gates on a register.
* `Universality.pauliX`, `Universality.pauliY`, `Universality.pauliZ`: the one-qubit Pauli
  matrices.
* `Clifford.permMat f`: the matrix of a map `f` of bit strings, mapping `|s⟩` to `|f s⟩`.

## Main statements

* `Clifford.hadamard_mem_unitaryGroup`, `Clifford.rot_mem_unitaryGroup`,
  `Clifford.cnot_mem_unitaryGroup`, `Clifford.cz_mem_unitaryGroup`: the gates are unitary.
-/

open Matrix

namespace Qubit

/-- The Hadamard matrix `(1/√2) [[1, 1], [1, -1]]` (Gottesman, eq. (6.5), p. 89). -/
noncomputable def hadamard : Matrix F2 F2 ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Matrix.of fun a b : F2 => (-1 : ℂ) ^ (a.val * b.val)

/-- The rotation `R_θ = diag(e^{-iθ}, e^{iθ})` about the `Z` axis (Gottesman, eq. (6.7),
p. 89). The phase gate is `R_{π/4}` and the `π/8` gate is `R_{π/8}`. -/
noncomputable def rot (θ : ℝ) : Matrix F2 F2 ℂ :=
  Matrix.diagonal fun a : F2 => Complex.exp ((-1 : ℂ) ^ (a.val + 1) * θ * Complex.I)

/-- The lower diagonal entry of `rot θ` is `exp(iθ)`. -/
theorem rot_apply_one_one_eq_exp (θ : ℝ) : rot θ 1 1 = Complex.exp (θ * Complex.I) := by
  rw [rot, Matrix.diagonal_apply_eq, show (1 : F2).val + 1 = 2 from rfl]
  ring_nf

/-- The Hadamard matrix is symmetric. -/
theorem transpose_hadamard : hadamard.transpose = hadamard := by
  ext a b
  simp [hadamard, mul_comm]

/-- The rotation `R_θ` is symmetric. -/
theorem transpose_rot (θ : ℝ) : (rot θ).transpose = rot θ :=
  Matrix.diagonal_transpose _

/-- A one-qubit `Z`-rotation is unitary. -/
theorem rot_mem_unitaryGroup (θ : ℝ) : rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-qubit matrix `K` acting on qubit `j` of the register `ι`, with the identity on the
other qubits. -/
noncomputable def onSite (j : ι) (K : Matrix F2 F2 ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) j K)

/-- The entries of a one-qubit matrix on qubit `j`: the basis vectors must agree on the other
qubits. -/
theorem onSite_apply (j : ι) (K : Matrix F2 F2 ℂ) (t s : ι → F2) :
    onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  unfold onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

/-- Adding two matrices on qubit `j` adds them before placing them. -/
theorem onSite_add (j : ι) (A B : Matrix F2 F2 ℂ) : onSite j (A + B) = onSite j A + onSite j B := by
  ext t s
  rw [Matrix.add_apply, onSite_apply, onSite_apply, onSite_apply]
  split_ifs <;> simp

/-- The action of an operator on one qubit. -/
theorem onSite_mulVec (q : ι) (K : Matrix F2 F2 ℂ)
    (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    (onSite q K *ᵥ ψ) v = ∑ c, K (v q) c * ψ (Function.update v q c) := by
  have hc : ∀ c, K (v q) c * ψ (Function.update v q c) =
      ∑ s, if s = Function.update v q c then K (v q) (s q) * ψ s else 0 := fun c => by
    rw [Finset.sum_ite_eq']; simp
  simp only [mulVec, dotProduct, onSite_apply, hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : ∀ i ≠ q, v i = s i
  · have hs : s = Function.update v q (s q) := funext fun i => by
      by_cases hi : i = q
      · subst hi; simp
      · simp [hi, h i hi]
    rw [Finset.sum_eq_single (s q)]
    · simp only [← hs, ↓reduceIte, eq_true h]
    · intro c _ hc
      have : s ≠ Function.update v q c := fun hs' => hc (by rw [hs']; simp)
      simp only [this, ↓reduceIte]
    · simp
  · simp only [eq_false h, ↓reduceIte, zero_mul]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    have : s ≠ Function.update v q c := fun hs => h fun i hi => by rw [hs]; simp [hi]
    simp only [this, ↓reduceIte]

@[simp] theorem onSite_one (j : ι) : onSite j (1 : Matrix F2 F2 ℂ) = 1 := by
  unfold onSite
  rw [Function.update_eq_self_iff.2 rfl]
  exact Matrix.piKron_one

theorem onSite_mul (j : ι) (K L : Matrix F2 F2 ℂ) : onSite j K * onSite j L = onSite j (K * L) := by
  unfold onSite
  rw [Matrix.piKron_mul]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- One-qubit matrices on different qubits commute. -/
theorem onSite_mul_comm {i j : ι} (hij : i ≠ j) (K L : Matrix F2 F2 ℂ) :
    onSite i K * onSite j L = onSite j L * onSite i K := by
  unfold onSite
  rw [Matrix.piKron_mul, Matrix.piKron_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- One-qubit matrices on the qubits of a set commute pairwise. -/
theorem pairwise_commute_onSite (U : ι → Matrix F2 F2 ℂ) (s : Set ι) :
    s.Pairwise fun i j => Commute (onSite i (U i)) (onSite j (U j)) :=
  fun _ _ _ _ hij => onSite_mul_comm hij _ _

/-- The product of the matrices `U i` on the qubits `i` of a set `s` is the Kronecker product
with `U i` on `s` and `1` outside `s`. -/
theorem noncommProd_onSite_eq_piKron (U : ι → Matrix F2 F2 ℂ) (s : Finset ι)
    (hcomm : (s : Set ι).Pairwise fun i j => Commute (onSite i (U i)) (onSite j (U j))) :
    s.noncommProd (fun i => onSite i (U i)) hcomm =
      Matrix.piKron fun i => if i ∈ s then U i else 1 := by
  induction s using Finset.induction with
  | empty => simp [Matrix.piKron_one]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ih]
    unfold onSite
    rw [Matrix.piKron_mul]
    congr 1
    funext i
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

/-- The Kronecker product of the matrices `U i` is the product of the matrices `U i` on the
single qubits. -/
theorem piKron_eq_noncommProd_onSite (U : ι → Matrix F2 F2 ℂ) :
    Matrix.piKron U =
      Finset.univ.noncommProd (fun i => onSite i (U i)) (pairwise_commute_onSite U _) := by
  rw [noncommProd_onSite_eq_piKron]
  simp

theorem onSite_conjTranspose (j : ι) (K : Matrix F2 F2 ℂ) : (onSite j K)ᴴ = onSite j Kᴴ := by
  unfold onSite
  rw [Matrix.piKron_conjTranspose]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- The one-qubit Hadamard matrix is unitary. -/
theorem hadamard_mem_unitaryGroup : Qubit.hadamard ∈ Matrix.unitaryGroup F2 ℂ := by
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext a b
  rw [Qubit.hadamard, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar,
    hsq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [conjTranspose_apply, show (1 : F2).val = 1 from rfl] <;>
    norm_num

/-- The Hadamard matrix is Hermitian. -/
theorem hadamard_conjTranspose : hadamardᴴ = hadamard := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [hadamard, Matrix.conjTranspose_apply, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl]

end Qubit

/-- A product operator of unitaries is unitary. -/
theorem Matrix.piKron_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Matrix F2 F2 ℂ} (hK : ∀ i, K i ∈ Matrix.unitaryGroup F2 ℂ) :
    Matrix.piKron K ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.piKron_conjTranspose,
    Matrix.piKron_mul]
  have h1 : (fun i => (K i)ᴴ * K i) = fun _ => (1 : Matrix F2 F2 ℂ) := by
    funext i; exact (Matrix.mem_unitaryGroup_iff').mp (hK i)
  rw [h1, Matrix.piKron_one]

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Permutation matrices of maps of bit strings -/

/-- The matrix of a map `f` of bit strings: entry `1` at `(f s, s)` and `0` elsewhere. -/
def permMat (f : (ι → F2) → (ι → F2)) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = f s then 1 else 0

theorem permMat_mul_permMat (f g : (ι → F2) → (ι → F2)) :
    permMat f * permMat g = permMat (f ∘ g) := by
  ext s' s
  rw [Matrix.mul_apply, Finset.sum_eq_single (g s)]
  · simp [permMat]
  · intro u _ hu
    simp [permMat, hu]
  · simp

theorem diagonal_mul_permMat (d : (ι → F2) → ℂ) (f : (ι → F2) → (ι → F2)) :
    Matrix.diagonal d * permMat f = Matrix.of fun s' s => if s' = f s then d s' else 0 := by
  ext s' s
  rw [Matrix.diagonal_mul]
  simp [permMat]

theorem permMat_mul_diagonal (d : (ι → F2) → ℂ) (f : (ι → F2) → (ι → F2)) :
    permMat f * Matrix.diagonal d = Matrix.of fun s' s => if s' = f s then d s else 0 := by
  ext s' s
  rw [Matrix.mul_diagonal]
  simp [permMat]

omit [DecidableEq ι] in
theorem permMat_id : permMat (id : (ι → F2) → (ι → F2)) = 1 := by
  ext s' s
  simp [permMat, Matrix.one_apply]

omit [DecidableEq ι] in
theorem permMat_conjTranspose_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : (permMat f)ᴴ = permMat f := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply, apply_ite star, star_one,
    star_zero, eq_comm (a := s), hf.eq_iff]

theorem permMat_mul_self_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : permMat f * permMat f = 1 := by
  rw [permMat_mul_permMat, hf.comp_self, permMat_id]

theorem permMat_mul_diagonal_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) (d : (ι → F2) → ℂ) :
    permMat f * Matrix.diagonal d = Matrix.diagonal (d ∘ f) * permMat f := by
  rw [permMat_mul_diagonal, diagonal_mul_permMat]
  ext s' s
  simp only [Matrix.of_apply, Function.comp_apply]
  by_cases h : s' = f s
  · subst h
    simp [hf s]
  · simp [h]

theorem permMat_mem_unitaryGroup_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    permMat_conjTranspose_of_involutive hf, permMat_mul_self_of_involutive hf]

theorem mul_permMat_apply (f : (ι → F2) → (ι → F2)) (M : Matrix (ι → F2) (ι → F2) ℂ)
    (t s : ι → F2) : (M * permMat f) t s = M t (f s) := by
  simp [Matrix.mul_apply, permMat]

theorem permMat_mulVec_apply {f : (ι → F2) → (ι → F2)} (hf : Function.Involutive f)
    (v : (ι → F2) → ℂ) (t : ι → F2) : (permMat f *ᵥ v) t = v (f t) := by
  simp [Matrix.mulVec, dotProduct, permMat, ← hf.eq_iff]

theorem permMat_mul_apply {f : (ι → F2) → (ι → F2)} (hf : Function.Involutive f)
    (M : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) : (permMat f * M) t s = M (f t) s :=
  permMat_mulVec_apply hf (fun u => M u s) t

/-! ### The gates -/

/-- The Hadamard gate on qubit `j` (Gottesman, eq. (6.5), p. 89). -/
noncomputable def hadamard (j : ι) : Matrix (ι → F2) (ι → F2) ℂ := Qubit.onSite j Qubit.hadamard

/-- The rotation `R_θ` on qubit `j` (Gottesman, eq. (6.7), p. 89). -/
noncomputable def rot (θ : ℝ) (j : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Qubit.onSite j (Qubit.rot θ)

/-- The phase gate `R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4})` on qubit `j` (Gottesman, eq. (6.8),
p. 89). -/
noncomputable def phaseGate (j : ι) : Matrix (ι → F2) (ι → F2) ℂ := rot (Real.pi / 4) j

/-- The controlled-NOT with control `c` and target `t`: it maps the basis vector `|s⟩` to the
basis vector with the bit `s c` added to the bit at `t` (Gottesman, eq. (6.11), p. 89). -/
def cnot (c t : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = Function.update s t (s t + s c) then 1 else 0

/-- The controlled-`Z` on the qubits `a`, `b`: the diagonal matrix with entry `-1` at the basis
vectors with both bits set (Gottesman, eq. (6.16), p. 90). -/
def cz (a b : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun s => (-1 : ℂ) ^ ((s a).val * (s b).val)

/-- The swap of the qubits `a` and `b` (Gottesman, eq. (6.19), p. 90). -/
def swap (a b : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = s ∘ Equiv.swap a b then 1 else 0

/-! ### Unitarity -/

/-- `(1/√2)² = 1/2`, the normalization of a Hadamard gate. -/
theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- A product of entrywise deltas is the delta of the two words. -/
theorem _root_.Fintype.prod_ite_apply_eq {ι α : Type*} [Fintype ι] [DecidableEq α] (u v : ι → α) :
    (∏ i, if u i = v i then (1 : ℂ) else 0) = if u = v then 1 else 0 := by
  simp only [Fintype.prod_boole, funext_iff]

/-- `√2² = 2` in the complex numbers. -/
theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The one-qubit Hadamard matrix is unitary. -/
theorem qubit_hadamard_conjTranspose_mul_self :
    Qubit.hadamardᴴ * Qubit.hadamard = 1 := by
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext a b
  rw [Qubit.hadamard, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hstar, inv_sqrt_two_mul_self, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Matrix.conjTranspose_apply, show (1 : F2).val = 1 from rfl] <;>
    norm_num

/-- The Hadamard gate is self-adjoint. -/
theorem hadamard_conjTranspose (j : ι) : (hadamard j)ᴴ = hadamard j := by
  rw [hadamard, Qubit.onSite_conjTranspose, Qubit.hadamard_conjTranspose]

/-- The Hadamard gate is unitary. -/
theorem hadamard_mem_unitaryGroup (j : ι) : hadamard j ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamard,
    Qubit.onSite_conjTranspose, Qubit.onSite_mul, qubit_hadamard_conjTranspose_mul_self,
    Qubit.onSite_one]

/-- The rotations `R_θ` are unitary. -/
theorem rot_mem_unitaryGroup (θ : ℝ) (j : ι) : rot θ j ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, rot, Qubit.onSite_conjTranspose,
    Qubit.onSite_mul]
  have hrot : (Qubit.rot θ)ᴴ * Qubit.rot θ = 1 := by
    rw [Qubit.rot, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with a
    change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
        Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal, Complex.conj_I]
  rw [hrot, Qubit.onSite_one]

private theorem cnot_eq_permMat (c t : ι) : cnot c t = permMat (F2.cnotMap c t) := rfl

/-- Action of `Clifford.cnot c t` on a state vector: it adds the control bit `s c` to the target
bit `s t`. -/
theorem cnot_mulVec_apply {c t : ι} (h : c ≠ t) (v : (ι → F2) → ℂ) (s : ι → F2) :
    (cnot c t *ᵥ v) s = v (Function.update s t (s t + s c)) :=
  permMat_mulVec_apply (F2.cnotMap_cnotMap h) v s

/-- The controlled-NOT is its own inverse. -/
theorem cnot_mul_cnot {c t : ι} (h : c ≠ t) : cnot c t * cnot c t = 1 :=
  permMat_mul_self_of_involutive (F2.cnotMap_cnotMap h)

/-- The controlled-NOT matrix is symmetric. -/
theorem transpose_cnot {c t : ι} (h : c ≠ t) : (cnot c t)ᵀ = cnot c t := by
  ext s' s
  simp only [transpose_apply, cnot, of_apply]
  have hiff : s = Function.update s' t (s' t + s' c) ↔ s' = Function.update s t (s t + s c) := by
    constructor <;> rintro rfl <;> funext i <;> by_cases hi : i = t <;>
      simp [hi, h, add_assoc, F2.add_self]
  simp only [hiff]

/-- The controlled-NOT is Hermitian. -/
theorem conjTranspose_cnot {c t : ι} (h : c ≠ t) : (cnot c t)ᴴ = cnot c t :=
  permMat_conjTranspose_of_involutive (F2.cnotMap_cnotMap h)

/-- The controlled-NOT is unitary. -/
theorem cnot_mem_unitaryGroup {c t : ι} (h : c ≠ t) :
    cnot c t ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  permMat_mem_unitaryGroup_of_involutive (F2.cnotMap_cnotMap h)

/-- The controlled-`Z` is unitary. -/
theorem cz_mem_unitaryGroup (a b : ι) : cz a b ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cz,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with s
  change star ((-1 : ℂ) ^ ((s a).val * (s b).val)) * (-1 : ℂ) ^ ((s a).val * (s b).val) = 1
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The matrix of the qubit Pauli operator `X`. -/
def _root_.Universality.pauliX : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if a = b + 1 then 1 else 0

/-- Single-qubit Pauli `Y` matrix `[[0, -i], [i, 0]]`. -/
def _root_.Universality.pauliY : Matrix F2 F2 ℂ :=
  Matrix.of fun a b : F2 => if a = b + 1 then Complex.I * (-1 : ℂ) ^ b.val else 0

/-- Single-qubit Pauli `Z` matrix `[[1, 0], [0, -1]]`. -/
def _root_.Universality.pauliZ : Matrix F2 F2 ℂ :=
  Matrix.diagonal fun a : F2 => (-1 : ℂ) ^ a.val

/-- The matrix `diag(1, -1)` is an involution. -/
theorem _root_.Universality.pauliZ_mul_pauliZ :
    Universality.pauliZ * Universality.pauliZ = 1 := by
  rw [Universality.pauliZ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  rw [← pow_add, ← two_mul, pow_mul]
  simp

omit [Fintype ι] in
/-- Flipping the bit `j`: `t = s + e_j` exactly when `t` and `s` differ at `j` and nowhere else. -/
theorem _root_.Qubit.eq_add_single_iff (j : ι) (t s : ι → F2) :
    t = s + Pi.single j 1 ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j + 1 := by
  constructor
  · intro ht
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [Pi.single_eq_of_ne hi] using congrFun ht i
    · simpa using congrFun ht j
  · rintro ⟨hne, hj⟩
    ext i
    by_cases hi : i = j
    · subst hi; simpa using hj
    · simp [Pi.single_eq_of_ne hi, hne i hi]

end Clifford
