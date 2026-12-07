/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Clifford.Matrix.Group
import FTQCSkel.Clifford.Circuit
import FTQCSkel.Quantum.Register.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix

/-!
# The matrices of the standard Clifford gates

The Hadamard gate, the rotations `R_θ = diag(e^{-iθ}, e^{iθ})` with the phase gate `R_{π/4}`,
the controlled-NOT, the controlled-`Z` and the swap, as matrices on the register `ι → F2`; the
proof that they are Clifford gates acting on the Pauli group by the automorphisms of
`FTQCSkel.Clifford.Gate`; the generation of the Clifford group by these gates and phases
(Theorem 6.8); and the statement that the Clifford group together with any other gate is
universal (Theorem 6.9).

Phases. The book's phase gate is `R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4})`, of determinant one; the
gate `diag(1, i)` common elsewhere is `e^{iπ/4} R_{π/4}`. The scalar matrices produced by the
gates are roots of unity: `(R_{π/4})^2 = -i Z` and `(R_{π/4} H)^3 = -i`, while
`(diag(1, i) H)^3 = e^{iπ/4}`, a primitive eighth root of unity. None of this affects the action
on the Pauli group.

Source: Gottesman, Sections 6.1.3, 6.3 and 6.5.

## Main definitions

* `Qubit.hadamard`, `Qubit.rot θ`: the one-qubit matrices; `Qubit.onSite j K`: a one-qubit
  matrix acting on qubit `j` of a register.
* `Clifford.hadamard j`, `Clifford.rot θ j`, `Clifford.phaseGate j`, `Clifford.cnot c t`,
  `Clifford.cz a b`, `Clifford.swap a b`: the gates on a register.
* `CliffordGate.toMatrix`, `CliffordCircuit.toMatrix`: the matrix of an elementary gate and of
  a circuit.
* `Clifford.gateSet ι`: the Hadamard, phase and controlled-NOT gates in the unitary group.

## Main statements

* `Clifford.hadamard_mul_toMatrix`, `Clifford.phaseGate_mul_toMatrix`,
  `Clifford.cnot_mul_toMatrix`, `Clifford.cz_mul_toMatrix`: the conjugation tables
  (eqs. (6.6), (6.9), (6.12)).
* `CliffordCircuit.toMatrix_mul_toMatrix`: a circuit conjugates the matrix of `P` to the matrix
  of `C.apply P` (Procedure 6.2 against the matrix semantics).
* `Clifford.phaseGate_mul_phaseGate`, `Clifford.phaseGate_mul_hadamard_pow_three`,
  `Clifford.smul_phaseGate_mul_hadamard_pow_three`: the phases.
* `Clifford.exists_smul_mem_closure_gateSet`: Theorem 6.8.
* `Clifford.specialUnitaryGroup_subset_closure`: Theorem 6.9.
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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-qubit matrix `K` acting on qubit `j` of the register `ι`, with the identity on the
other qubits. -/
noncomputable def onSite (j : ι) (K : Matrix F2 F2 ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) j K)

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

theorem onSite_conjTranspose (j : ι) (K : Matrix F2 F2 ℂ) : (onSite j K)ᴴ = onSite j Kᴴ := by
  unfold onSite
  rw [Matrix.piKron_conjTranspose]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

end Qubit

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

-- SKEL unit=clifford.matrix.gates size=S route=`onSite_conjTranspose`, `onSite_mul`, `onSite_one`
--   reduce to `Qubit.hadamardᴴ * Qubit.hadamard = 1`, a `2 × 2` computation with
--   `Real.mul_self_sqrt` (entries by `fin_cases` on `F2`)
/-- The Hadamard gate is unitary. -/
theorem hadamard_mem_unitaryGroup (j : ι) : hadamard j ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  sorry

-- SKEL unit=clifford.matrix.gates size=S route=`onSite_*` reduce to the diagonal `2 × 2` case;
--   `star (exp (± θ I)) * exp (± θ I) = 1` by `Complex.exp_conj` and `Complex.exp_add`
/-- The rotations `R_θ` are unitary. -/
theorem rot_mem_unitaryGroup (θ : ℝ) (j : ι) : rot θ j ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  sorry

-- SKEL unit=clifford.matrix.gates size=S route=`cnot c t` is the permutation matrix of the
--   involution `s ↦ update s t (s t + s c)` (an involution because `c ≠ t`); its adjoint is its
--   transpose; entrywise product
/-- The controlled-NOT is unitary. -/
theorem cnot_mem_unitaryGroup {c t : ι} (h : c ≠ t) :
    cnot c t ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  sorry

-- SKEL unit=clifford.matrix.gates size=S route=diagonal with entries `±1`:
--   `diagonal_conjTranspose`, `diagonal_mul_diagonal`
/-- The controlled-`Z` is unitary. -/
theorem cz_mem_unitaryGroup (a b : ι) : cz a b ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  sorry

/-! ### The conjugation tables -/

-- SKEL unit=clifford.matrix.gates size=M route=entries: with `Pauli.toMatrix_apply` and
--   `piKron_apply` both sides at `(t, s)` vanish unless `t` and `s + P.x` agree off `j`; at `j`
--   it is the one-qubit identity `H X^a Z^b = (-1)^(a b) X^b Z^a H`, four cases of `(a, b)`
--   and four entries each. Alternatively prove it for `P = X i`, `Z i` and phases and extend by
--   multiplicativity (`Pauli.closure_generators`, `Subgroup.closure_induction`)
/-- The Hadamard gate conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.hadamard j P`: `H X H† = Z`, `H Z H† = X`, `H Y H† = -Y` (Gottesman, eq. (6.6),
p. 89). -/
theorem hadamard_mul_toMatrix (j : ι) (P : Pauli ι) :
    hadamard j * toMatrix P = toMatrix (PauliAut.hadamard j P) * hadamard j := by
  sorry

-- SKEL unit=clifford.matrix.gates size=M route=`phaseGate j` is diagonal with entry
--   `exp (∓ I π / 4)` according to `s j`; compare entries with `Pauli.toMatrix_apply`: the
--   ratio of the diagonal entries at `s + P.x` and `s` is `1` if `P.x j = 0` and `± I` otherwise,
--   which is the factor `I ^ (P.x j).val * (-1) ^ (P.x j * s j)` of `phaseFun`
--   (`Complex.exp_mul_I`, `Real.cos_pi_div_two`, `Real.sin_pi_div_two`)
/-- The phase gate conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.phaseGate j P`: `R X R† = Y`, `R Y R† = -X`, `R Z R† = Z` for `R = R_{π/4}`
(Gottesman, eq. (6.9), p. 89). -/
theorem phaseGate_mul_toMatrix (j : ι) (P : Pauli ι) :
    phaseGate j * toMatrix P = toMatrix (PauliAut.phaseGate j P) * phaseGate j := by
  sorry

-- SKEL unit=clifford.matrix.gates size=M route=`cnot c t` is the permutation matrix of the
--   linear involution `f s = update s t (s t + s c)`; both sides at `(t', s)` are the indicator
--   of `t' = f (s + P.x) = f s + f P.x` times `I ^ k * (-1) ^ (P.z ⬝ᵥ s)`; the exponent on the
--   right is `(cnotFun c t P).z ⬝ᵥ f s = P.z ⬝ᵥ s` (as in `Pauli.cnotFun_mul`)
/-- The controlled-NOT conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.cnot c t h P`: `X ⊗ I ↦ X ⊗ X`, `I ⊗ X ↦ I ⊗ X`, `Z ⊗ I ↦ Z ⊗ I`, `I ⊗ Z ↦ Z ⊗ Z`
(Gottesman, eq. (6.12), p. 89). -/
theorem cnot_mul_toMatrix (c t : ι) (h : c ≠ t) (P : Pauli ι) :
    cnot c t * toMatrix P = toMatrix (PauliAut.cnot c t h P) * cnot c t := by
  sorry

-- SKEL unit=clifford.matrix.gates size=M route=`cz a b` is diagonal; compare entries: the ratio
--   of the diagonal entries at `s + P.x` and at `s` is
--   `(-1) ^ (P.x a * s b + P.x b * s a + P.x a * P.x b)`, the sign produced by `czFun`
/-- The controlled-`Z` conjugates the matrix of a Pauli operator `P` to the matrix of
`PauliAut.cz a b h P`: `X ⊗ I ↦ X ⊗ Z`, `I ⊗ X ↦ Z ⊗ X`, and the `Z` operators are fixed
(Gottesman, eq. (6.18), p. 90). -/
theorem cz_mul_toMatrix (a b : ι) (h : a ≠ b) (P : Pauli ι) :
    cz a b * toMatrix P = toMatrix (PauliAut.cz a b h P) * cz a b := by
  sorry

/-! ### Phases and relations -/

-- SKEL unit=clifford.matrix.gates size=S route=`onSite_mul`; `Qubit.rot (π/4) * Qubit.rot (π/4)`
--   is `diagonal (exp (∓ I π / 2)) = diagonal (∓ I)`; compare with `Pauli.toMatrix_Z_apply`
/-- The square of the phase gate is `-i Z`.

**Book erratum:** the proof of Theorem 6.8 (p. 100) says `Z = (R_{π/4})^2`. With the book's
definition of `R_{π/4}` the correct identity is `Z = i (R_{π/4})^2`. -/
theorem phaseGate_mul_phaseGate (j : ι) :
    phaseGate j * phaseGate j = (-Complex.I) • toMatrix (Z j) := by
  sorry

-- SKEL unit=clifford.matrix.gates size=S route=`onSite_mul` reduces to the `2 × 2` identity
--   `(Qubit.rot (π/4) * Qubit.hadamard) ^ 3 = -I • 1`, computed entrywise:
--   `(diag(1, i) H)^3 = ((1 + i)/√2) • 1` and `exp (-3 I π / 4) * (1 + I) / √2 = -I`
/-- `(R_{π/4} H)^3 = -i`: the phase gate and the Hadamard gate generate the fourth roots of
unity as global phases. -/
theorem phaseGate_mul_hadamard_pow_three (j : ι) :
    (phaseGate j * hadamard j) ^ 3 = (-Complex.I) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  sorry

-- SKEL unit=clifford.matrix.gates size=S route=from `phaseGate_mul_hadamard_pow_three`:
--   `(ω • A) ^ 3 = ω ^ 3 • A ^ 3` and `exp (3 I π / 4) * (-I) = exp (I π / 4)`
/-- With the normalization `diag(1, i) = e^{iπ/4} R_{π/4}` of the phase gate,
`(diag(1, i) H)^3 = e^{iπ/4}`: the gates `diag(1, i)` and `H` generate the eighth roots of unity
as global phases. -/
theorem smul_phaseGate_mul_hadamard_pow_three (j : ι) :
    ((Complex.exp (Real.pi / 4 * Complex.I) • phaseGate j) * hadamard j) ^ 3 =
      Complex.exp (Real.pi / 4 * Complex.I) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  sorry

-- SKEL unit=clifford.matrix.gates size=M route=entries: `hadamard b` on both sides of the
--   permutation matrix `cnot a b` gives `(1/2) ∑ over the bit at b` of signs, which is the
--   diagonal sign `(-1) ^ (s a * s b)`; reduce to the two-qubit computation on the bits at
--   `a`, `b`
/-- The controlled-`Z` is the controlled-NOT conjugated by a Hadamard gate on the target, as
matrices and with no phase (Gottesman, eq. (6.17), p. 90). -/
theorem cz_eq (a b : ι) (h : a ≠ b) : cz a b = hadamard b * cnot a b * hadamard b := by
  sorry

-- SKEL unit=clifford.matrix.gates size=S route=all four matrices are permutation matrices of
--   maps of bit strings; compose the three maps and compare with `s ∘ Equiv.swap a b` bit by
--   bit (`a ≠ b`, `x + x = 0`)
/-- The swap is a product of three controlled-NOT gates with alternating directions, as matrices
(Gottesman, eq. (6.20), p. 90). -/
theorem swap_eq (a b : ι) (h : a ≠ b) : swap a b = cnot a b * cnot b a * cnot a b := by
  sorry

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

namespace Clifford

open Pauli

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Hadamard gates, the phase gates `R_{π/4}` and the controlled-NOT gates on the register
`ι`, as a set of unitaries (Gottesman, Theorem 6.8, p. 100). -/
def gateSet : Set (Matrix.unitaryGroup (ι → F2) ℂ) :=
  {V | (∃ j, (V : Matrix (ι → F2) (ι → F2) ℂ) = hadamard j) ∨
    (∃ j, (V : Matrix (ι → F2) (ι → F2) ℂ) = phaseGate j) ∨
    ∃ c t, c ≠ t ∧ (V : Matrix (ι → F2) (ι → F2) ℂ) = cnot c t}

variable {ι}

-- SKEL unit=clifford.matrix.gates size=S route=`Subgroup.closure_le`; each generator is in the
--   Clifford group by `exists_conjAut_eq_of_forall_mul_eq` and the conjugation tables
/-- The generating gates are in the Clifford group. -/
theorem closure_gateSet_le : Subgroup.closure (gateSet ι) ≤ Clifford ι := by
  sorry

-- SKEL unit=clifford.matrix.gates size=M route=by `CliffordCircuit.exists_toPauliAut_eq` (in its
--   proof the circuit uses only `H`, `S`, `CNOT`; restate it so, or use
--   `PauliAut.closure_gateSet` with `Subgroup.closure_induction`) there is `V` in the closure
--   with the same action on the Pauli group as `U` (`CliffordCircuit.toMatrix_mul_toMatrix`,
--   `exists_conjAut_eq_of_forall_mul_eq`); then `exists_smul_eq_of_forall_conj_eq`
/-- Every Clifford unitary is a product of Hadamard gates, phase gates `R_{π/4}`, controlled-NOT
gates and a phase (Gottesman, Theorem 6.8, p. 100). The phase cannot be omitted: the group
generated by the gates is countable, while the Clifford group contains all phases. -/
theorem exists_smul_mem_closure_gateSet (U : Clifford ι) :
    ∃ c : ℂ, ∃ V ∈ Subgroup.closure (gateSet ι),
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
        c • (V : Matrix (ι → F2) (ι → F2) ℂ) := by
  sorry

-- SKEL unit=clifford.matrix.universal size=XL route=not planned. The proof needs: the Clifford
--   group modulo phases is a maximal finite subgroup of the projective unitary group, and a
--   closed infinite subgroup of `SU(2^n)` containing it is everything (Nebe, Rains, Sloane); for
--   one qubit it follows from the classification of closed subgroups of `SU(2)`. State only
/-- A group of unitaries of determinant one that contains every Clifford unitary of determinant
one and some unitary outside the Clifford group is dense in the special unitary group: every
unitary of determinant one is a limit of elements of the group (Gottesman, Theorem 6.9,
p. 107).

**Book ambiguity:** the book writes `Ĉ_n ⊂ G ⊆ SU(2^n)` and `G ≠ Ĉ_n`, although `Ĉ_n` is a
quotient of the Clifford group and not a subgroup of `SU(2^n)`. The reading formalized here: `G`
contains the Clifford unitaries of determinant one (which map onto `Ĉ_n`) and an element that
is not in the Clifford group. -/
theorem specialUnitaryGroup_subset_closure {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    (hne : ∃ U ∈ G, U ∉ Clifford ι) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) := by
  sorry

end Clifford
