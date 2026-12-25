/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCodeHXYLogical

/-!
# Measuring a transversal operator with a GHZ-controlled gate

Gidney–Shutty–Jones (*Magic state cultivation*, arXiv:2409.17595, §2.3) check the logical `T`
state by measuring the logical `H_XY`: an ancilla register in the GHZ state
`(|0⋯0⟩ + |1⋯1⟩)/√2` controls `H_XY` on each data qubit (`C(a_i → H_XY on qubit i)` for every
`i`), and the parity of the ancilla in the `X` basis (the GHZ parity, the eigenvalue of
`X^{⊗n}` on the ancilla) is read out. By phase kickback this measures the transversal operator
`U = H_XY^{⊗n}`.

The ancilla qubits are `α` and the data qubits `ι`; the joint register is `α ⊕ ι`.

* `GHZCheck.ctrl M`: the operator applying `M a` to the data when the ancilla is in the basis
  state `a` (for `M a = ⊗_i A^{a_i}` it is the product of the controlled gates `C(a_i → A_i)`,
  `GHZCheck.ctrlTransversal`); `GHZCheck.ctrl_mulVec_tens_basis`: its action on
  `|a⟩ ⊗ ψ`.
* `GHZCheck.parityProj b`: the projector `(1 + (-1)^b X^{⊗α})/2` onto the ancilla parity `b`.
* `GHZCheck.parityProj_ctrl_ghz`: **the GHZ-controlled measurement**: for any `M` with
  `M 0 = 1`, projecting `ctrl M (|GHZ⟩ ⊗ ψ)` onto the parity `b` leaves
  `|GHZ_b⟩ ⊗ (ψ + (-1)^b U ψ)/2`, `U = M 1`. When `U² = 1` the data factor is the projector
  onto the `(-1)^b` eigenspace of `U` applied to `ψ` (`GHZCheck.eigenProj_mul_self`,
  `GHZCheck.mulVec_eigenProj`): the parity of the ancilla measures `U`.
* `GHZCheck.parityProj_ctrlTransversal_ghz`: the instance `U = H_XY^{⊗n}` of
  Gidney–Shutty–Jones; on a code space preserved by `U` (`HXY.hxy_mem_codeSpace_colorCode`) this
  is the measurement of the logical `H_XY` (`HXY.hxy_mulVec_xMat_one`,
  `HXY.hxy_mulVec_zMat_one`).

Source: C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as
CNOT gates*, arXiv:2409.17595, §2.3 (the check of the `T` state by a GHZ-controlled transversal
`H_XY`).

**Scope restriction (noiseless check):** the statements are for ideal gates and measurements;
the double-checking protocol with a fault model is in
`FTQCLean/Stabilizer/GHZDoubleCheckTri7.lean` (Clifford form), and the postselection statistics
are not formalized (`docs/paper-gaps/gsj24_transversal_hxy.tex`).
-/

open Matrix RotatedCSS

namespace GHZCheck

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The product state `φ ⊗ ψ` of the ancilla `α` and the data `ι`. -/
def tens (φ : (α → F2) → ℂ) (ψ : (ι → F2) → ℂ) : (α ⊕ ι → F2) → ℂ :=
  fun z => φ (z ∘ Sum.inl) * ψ (z ∘ Sum.inr)

/-- The ancilla basis state `|a⟩`. -/
def basis (a : α → F2) : (α → F2) → ℂ := fun x => if x = a then 1 else 0

/-- **The controlled operator** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3): when the ancilla
is in the basis state `a`, apply `M a` to the data. -/
def ctrl (M : (α → F2) → Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (α ⊕ ι → F2) (α ⊕ ι → F2) ℂ :=
  Matrix.of fun z' z => if z' ∘ Sum.inl = z ∘ Sum.inl then M (z ∘ Sum.inl) (z' ∘ Sum.inr)
    (z ∘ Sum.inr) else 0

/-- Sums over the joint register split into sums over the ancilla and the data. -/
theorem sum_split (f : (α ⊕ ι → F2) → ℂ) :
    ∑ z, f z = ∑ a : α → F2, ∑ y : ι → F2, f (Sum.elim a y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α ι F2) _ _ fun z => by
    simp [Equiv.sumArrowEquivProdArrow])

/-- `ctrl M (|a⟩ ⊗ ψ) = |a⟩ ⊗ M a ψ`. -/
theorem ctrl_mulVec_tens_basis (M : (α → F2) → Matrix (ι → F2) (ι → F2) ℂ) (a : α → F2)
    (ψ : (ι → F2) → ℂ) :
    ctrl M *ᵥ tens (basis a) ψ = tens (basis a) (M a *ᵥ ψ) := by
  funext z'
  simp only [mulVec, dotProduct, ctrl, of_apply, tens, basis]
  rw [sum_split]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single (z' ∘ Sum.inl)]
  · by_cases h : z' ∘ Sum.inl = a
    · subst h; simp
    · simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

variable (α) in
/-- The ancilla all-ones vector, placed on the joint register. -/
def ancOnes : α ⊕ ι → F2 := Sum.elim 1 0

/-- `X^{⊗α}` on the ancilla, as a matrix on the joint register. -/
def xAnc : Matrix (α ⊕ ι → F2) (α ⊕ ι → F2) ℂ :=
  Matrix.of fun z' z => if z = z' + ancOnes α then 1 else 0

/-- **The parity projector** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3, the GHZ parity):
`(1 + (-1)^b X^{⊗α})/2`, the projector onto the outcome `b` of the measurement of `X^{⊗α}`. -/
noncomputable def parityProj (b : F2) : Matrix (α ⊕ ι → F2) (α ⊕ ι → F2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + ((-1 : ℂ) ^ b.val) • (xAnc : Matrix (α ⊕ ι → F2) (α ⊕ ι → F2) ℂ))

/-- `X^{⊗α}` acts by translating the ancilla bits. -/
theorem xAnc_mulVec_apply (v : (α ⊕ ι → F2) → ℂ) (z : α ⊕ ι → F2) :
    ((xAnc : Matrix (α ⊕ ι → F2) (α ⊕ ι → F2) ℂ) *ᵥ v) z = v (z + ancOnes α) := by
  simp only [mulVec, dotProduct, xAnc, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `X^{⊗α} (|a⟩ ⊗ ψ) = |a + 1⟩ ⊗ ψ`. -/
theorem xAnc_mulVec_tens_basis (a : α → F2) (ψ : (ι → F2) → ℂ) :
    (xAnc : Matrix (α ⊕ ι → F2) (α ⊕ ι → F2) ℂ) *ᵥ tens (basis a) ψ = tens (basis (a + 1)) ψ := by
  funext z
  rw [xAnc_mulVec_apply]
  simp only [tens, basis, ancOnes]
  have h1 : (z + Sum.elim (1 : α → F2) (0 : ι → F2)) ∘ Sum.inl = z ∘ Sum.inl + 1 := by
    funext i; simp
  have h2 : (z + Sum.elim (1 : α → F2) (0 : ι → F2)) ∘ Sum.inr = z ∘ Sum.inr := by
    funext i; simp
  have h3 : (z ∘ Sum.inl + 1 = a) ↔ (z ∘ Sum.inl = a + 1) := by
    constructor
    · rintro h; rw [← h]; funext i; simp [add_assoc, F2.add_self]
    · rintro h; rw [h]; funext i; simp [add_assoc, F2.add_self]
  simp only [h1, h2, h3]

/-- The ancilla GHZ state `|GHZ_b⟩ = (|0⋯0⟩ + (-1)^b |1⋯1⟩)/√2`. -/
noncomputable def ghz (b : F2) : (α → F2) → ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (basis 0 + ((-1 : ℂ) ^ b.val) • basis 1)

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem tens_add_left (φ φ' : (α → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    tens (φ + φ') ψ = tens φ ψ + tens φ' ψ := by
  funext z; simp [tens, add_mul]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem tens_smul_left (c : ℂ) (φ : (α → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    tens (c • φ) ψ = c • tens φ ψ := by
  funext z; simp [tens, mul_assoc]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem tens_add_right (φ : (α → F2) → ℂ) (ψ ψ' : (ι → F2) → ℂ) :
    tens φ (ψ + ψ') = tens φ ψ + tens φ ψ' := by
  funext z; simp [tens, mul_add]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem tens_smul_right (c : ℂ) (φ : (α → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    tens φ (c • ψ) = c • tens φ ψ := by
  funext z; simp only [tens, Pi.smul_apply, smul_eq_mul]; ring

/-- **The GHZ-controlled measurement** (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3): if
`M 0 = 1`, then projecting `ctrl M (|GHZ_0⟩ ⊗ ψ)` onto the ancilla parity `b` leaves
`|GHZ_b⟩ ⊗ (ψ + (-1)^b U ψ)/2` with `U = M 1`. -/
theorem parityProj_ctrl_ghz (M : (α → F2) → Matrix (ι → F2) (ι → F2) ℂ) (hM : M 0 = 1)
    (b : F2) (ψ : (ι → F2) → ℂ) :
    parityProj b *ᵥ (ctrl M *ᵥ tens (ghz 0) ψ) =
      tens (ghz b) ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (M 1 *ᵥ ψ))) := by
  have hσ : ((-1 : ℂ) ^ b.val) * ((-1 : ℂ) ^ b.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [ghz, show (0 : F2).val = 0 from rfl, pow_zero, one_smul, tens_smul_left,
    tens_add_left, mulVec_smul, mulVec_add, ctrl_mulVec_tens_basis, hM, one_mulVec, parityProj,
    smul_mulVec, add_mulVec, mulVec_smul, mulVec_add, xAnc_mulVec_tens_basis, zero_add,
    show (1 : α → F2) + 1 = 0 by funext i; simp [F2.add_self], tens_add_right, tens_smul_right,
    tens_smul_left]
  generalize (-1 : ℂ) ^ b.val = σ at hσ ⊢
  set s := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set A := tens (basis (0 : α → F2)) ψ
  set B := tens (basis (1 : α → F2)) (M 1 *ᵥ ψ)
  set C := tens (basis (1 : α → F2)) ψ
  set D := tens (basis (0 : α → F2)) (M 1 *ᵥ ψ)
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(2 : ℂ)⁻¹ * s * B z) * hσ

/-- `P_b = (1 + (-1)^b U)/2` is a projector when `U² = 1`. -/
theorem eigenProj_mul_self {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : U * U = 1) (b : F2) :
    ((2 : ℂ)⁻¹ • (1 + ((-1 : ℂ) ^ b.val) • U)) * ((2 : ℂ)⁻¹ • (1 + ((-1 : ℂ) ^ b.val) • U)) =
      (2 : ℂ)⁻¹ • (1 + ((-1 : ℂ) ^ b.val) • U) := by
  have hσ : ((-1 : ℂ) ^ b.val) * ((-1 : ℂ) ^ b.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hU, smul_add, smul_smul]
  generalize (-1 : ℂ) ^ b.val = σ at hσ ⊢
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (4 : ℂ)⁻¹ * (1 : Matrix (ι → F2) (ι → F2) ℂ) i j * hσ

/-- `U P_b = (-1)^b P_b` when `U² = 1`: the data factor of `parityProj_ctrl_ghz` lies in the
`(-1)^b` eigenspace of `U`. -/
theorem mulVec_eigenProj {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : U * U = 1) (b : F2)
    (ψ : (ι → F2) → ℂ) :
    U *ᵥ ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (U *ᵥ ψ))) =
      ((-1 : ℂ) ^ b.val) • ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (U *ᵥ ψ))) := by
  have hσ : ((-1 : ℂ) ^ b.val) * ((-1 : ℂ) ^ b.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [mulVec_smul, mulVec_add, mulVec_mulVec, hU, one_mulVec, smul_add, smul_smul]
  generalize (-1 : ℂ) ^ b.val = σ at hσ ⊢
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(2 : ℂ)⁻¹ * (U *ᵥ ψ) z) * hσ

/-- The transversal controlled gate `C(a_i → A on qubit i)` for every `i`: on the ancilla basis
state `a`, `⊗_i A^{a_i}` on the data (the ancilla and data qubits are paired, `α = ι`). -/
noncomputable def ctrlTransversal (A : Matrix F2 F2 ℂ) : Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ :=
  ctrl (rotOp A)

/-- **Measuring the transversal `H_XY` by a GHZ-controlled gate** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3): with `U = H_XY^{⊗n}`, projecting
`C(a_i → H_XY on qubit i) (|GHZ⟩ ⊗ ψ)` onto the ancilla parity `b` leaves
`|GHZ_b⟩ ⊗ (ψ + (-1)^b U ψ)/2`, and `(ψ + (-1)^b U ψ)/2` is an eigenvector of `U` with eigenvalue
`(-1)^b`: the parity measures `U`. -/
theorem parityProj_ctrlTransversal_ghz {ω : ℂ} (hω8 : ω ^ 8 = 1) (b : F2) (ψ : (ι → F2) → ℂ) :
    parityProj b *ᵥ (ctrlTransversal (aMat ω) *ᵥ tens (ghz 0) ψ) =
        tens (ghz b) ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat ω) 1 *ᵥ ψ))) ∧
      rotOp (aMat ω) 1 *ᵥ ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat ω) 1 *ᵥ ψ))) =
        ((-1 : ℂ) ^ b.val) •
          ((2 : ℂ)⁻¹ • (ψ + ((-1 : ℂ) ^ b.val) • (rotOp (aMat ω) 1 *ᵥ ψ))) := by
  have hU : rotOp (aMat ω) (1 : ι → F2) * rotOp (aMat ω) 1 = 1 := by
    rw [rotOp_mul (aMat_mul_self hω8), show (1 : ι → F2) + 1 = 0 by funext i; simp [F2.add_self],
      rotOp_zero]
  exact ⟨parityProj_ctrl_ghz _ (rotOp_zero _) b ψ, mulVec_eigenProj hU b ψ⟩

end GHZCheck
