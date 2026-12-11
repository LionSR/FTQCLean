/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QubitBathOps
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Operators on one register cell and the qubits

In the Hamiltonian model of Definition 15.2 the system Hamiltonian acts on the computer only, and
measurements are implemented coherently: the outcome of a location is written into a noiseless
qubit, the register cell of the location. On the state space `ℓ²((L → Bool) × (Q → F2)) ⊗ H` of
register, qubits and bath (`FTQCLean.FT.Tower.CoherentClifford`) such a term is a matrix on the
cell of one location and the qubits, acting as the identity on the other cells and on the bath.

## Main definitions

* `QHam.cellMat l k`: the operator of a matrix `k` on the cell `l` and the qubits.
* `QHam.cellBlock k b b'`: the block of `k` between the cell values `b` and `b'`.
* `QHam.slotMat M`: the matrix of the location operator `QCoh.slotOp l M` with the identity on
  the bath.

## Main statements

* `QHam.cellMat_mul`, `QHam.cellMat_one`, `QHam.cellMat_add`, `QHam.cellMat_smul`: `cellMat l` is
  a homomorphism of algebras.
* `QHam.isSelfAdjoint_cellMat`: it sends Hermitian matrices to self-adjoint operators.
* `QHam.continuous_cellMat`: it is continuous.
* `QHam.slotOp_eq_cellMat`: a location operator with the identity on the bath is of this form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 ("measurements and classical computation have been implemented
coherently with qubits, with noiseless qubits replacing classical bits").
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The operator of a matrix on the cell `l` and the qubits**: the identity on the other cells
and on the bath,
`(cellMat l k Ψ)(s, x) = ∑_{b, y} k (s l, x) (b, y) • Ψ (s[l := b], y)`. -/
noncomputable def cellMat (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    CoherentTower.Op (Cfg L Q) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cfg L Q => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : Cfg L Q =>
      ∑ c : Bool × (Q → F2), k (p.1 l, p.2) c •
        PiLp.proj (𝕜 := ℂ) 2 (fun _ : Cfg L Q => H) (Function.update p.1 l c.1, c.2)

/-- The components of `cellMat l k Ψ`. -/
theorem cellMat_apply (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ)
    (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    cellMat l k Ψ p =
      ∑ c : Bool × (Q → F2), k (p.1 l, p.2) c • Ψ (Function.update p.1 l c.1, c.2) := by
  simp [cellMat]

/-- The block of a matrix on a cell and the qubits between the cell values `b` and `b'`: a matrix
on the qubits. -/
def cellBlock (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) (b b' : Bool) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun u v => k (b, u) (b', v)

/-- The matrix on the cell and the qubits of a location operator: from the clear cell it writes
every bit `b` with the matrix `M b` on the qubits; it vanishes on the set cell. -/
def slotMat (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ :=
  Matrix.of fun c c' => if c'.1 = false then M c.1 c.2 c'.2 else 0

omit [Fintype Q] [DecidableEq Q] in
/-- The blocks of the matrix of a location operator: `M b` from the clear cell, `0` from the set
cell. -/
theorem cellBlock_slotMat (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (b b' : Bool) :
    cellBlock (slotMat M) b b' = if b' = false then M b else 0 := by
  ext u v
  simp only [cellBlock, slotMat, Matrix.of_apply]
  split_ifs <;> rfl

/-- **A location operator with the identity on the bath is the operator of a matrix on its cell
and the qubits.** -/
theorem slotOp_eq_cellMat (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    slotOp l M (fun _ => ContinuousLinearMap.id ℂ H) = cellMat l (slotMat M) := by
  ext Ψ p
  rw [cellMat_apply, slotOp_apply, Fintype.sum_prod_type]
  simp [slotMat]

/-- The identity matrix gives the identity operator. -/
theorem cellMat_one (l : L) : cellMat (H := H) l (1 : Matrix (Bool × (Q → F2)) _ ℂ) = 1 := by
  ext Ψ p
  rw [cellMat_apply, Finset.sum_eq_single (p.1 l, p.2)]
  · simp
  · intro c _ hc
    rw [Matrix.one_apply_ne (Ne.symm hc), zero_smul]
  · simp

/-- `cellMat l` is multiplicative. -/
theorem cellMat_mul (l : L) (k k' : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l (k * k') = cellMat l k * cellMat l k' := by
  ext Ψ p
  change cellMat l (k * k') Ψ p = cellMat l k (cellMat l k' Ψ) p
  simp only [cellMat_apply, Matrix.mul_apply, sum_smul, smul_sum,
    Function.update_self, Function.update_idem, smul_smul]
  exact sum_comm

/-- `cellMat l` is additive. -/
theorem cellMat_add (l : L) (k k' : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l (k + k') = cellMat l k + cellMat l k' := by
  ext Ψ p
  simp only [cellMat_apply, _root_.add_apply, PiLp.add_apply, Matrix.add_apply, add_smul,
    sum_add_distrib]

/-- `cellMat l` commutes with scalars. -/
theorem cellMat_smul (l : L) (c : ℂ) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l (c • k) = c • cellMat l k := by
  ext Ψ p
  simp only [cellMat_apply, _root_.smul_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_smul, smul_sum]

/-- The zero matrix gives the zero operator. -/
theorem cellMat_zero (l : L) :
    cellMat (H := H) l (0 : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) = 0 := by
  ext Ψ p
  simp [cellMat_apply]

/-- `cellMat l` commutes with finite sums. -/
theorem cellMat_sum {ι : Type*} (l : L) (s : Finset ι)
    (k : ι → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l (∑ i ∈ s, k i) = ∑ i ∈ s, cellMat l (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cellMat_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, cellMat_add, ih]

/-- The operator of a matrix on a cell and the qubits depends continuously on the matrix. -/
theorem continuous_cellMat (l : L) :
    Continuous fun k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ => cellMat (H := H) l k := by
  have h : (fun k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ => cellMat (H := H) l k) =
      fun k => ∑ c, ∑ c', k c c' • cellMat (H := H) l (Matrix.single c c' 1) := by
    funext k
    conv_lhs => rw [Matrix.matrix_eq_sum_single k]
    simp only [cellMat_sum, ← cellMat_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h]
  fun_prop

/-- The exchange of a configuration and a value of the cell `l` and the qubits:
`(p, c) ↦ ((p[l := c]), (p l, p_Q))`. -/
def cellSwap (l : L) (x : Cfg L Q × (Bool × (Q → F2))) : Cfg L Q × (Bool × (Q → F2)) :=
  ((Function.update x.1.1 l x.2.1, x.2.2), (x.1.1 l, x.1.2))

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- The exchange of a configuration and a value of the cell is an involution. -/
theorem cellSwap_involutive (l : L) : Function.Involutive (cellSwap (Q := Q) l) := by
  rintro ⟨⟨s, x⟩, b, y⟩
  simp [cellSwap]

/-- **A Hermitian matrix on a cell and the qubits gives a self-adjoint operator.** -/
theorem isSelfAdjoint_cellMat [CompleteSpace H] (l : L)
    {k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hk : k.IsHermitian) :
    IsSelfAdjoint (cellMat (H := H) l k) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ Φ
  simp only [PiLp.inner_apply, cellMat_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply, hk.apply]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp
    (Function.Involutive.toPerm (cellSwap l) (cellSwap_involutive l))
    (fun x : Cfg L Q × (Bool × (Q → F2)) =>
      k (x.1.1 l, x.1.2) x.2 * inner ℂ (Ψ x.1) (Φ (Function.update x.1.1 l x.2.1, x.2.2))))
  refine Fintype.sum_congr _ _ fun x => ?_
  simp [cellSwap]

/-- An operator on the cell `l` and the qubits keeps another cell `l'` clear. -/
theorem cellMat_apply_eq_zero_of_clear {l l' : L} (hl : l' ≠ l)
    (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : ∀ p : Cfg L Q, p.1 l' = true → Ψ p = 0) (p : Cfg L Q) (hp : p.1 l' = true) :
    cellMat l k Ψ p = 0 := by
  rw [cellMat_apply]
  refine sum_eq_zero fun c _ => ?_
  have h : Function.update p.1 l c.1 l' = true := by rw [Function.update_of_ne hl]; exact hp
  rw [hΨ _ h, smul_zero]

end QHam
