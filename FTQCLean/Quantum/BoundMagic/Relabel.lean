/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Clifford

/-!
# Relabelling qubits keeps a state in `B`

A bijection `e : κ ≃ κ'` of qubit labels moves an operator on the qubits `κ` to the qubits
`κ'` by the permutation matrix `P_e : |s⟩ ↦ |s ∘ e.symm⟩`. It maps Pauli matrices to Pauli
matrices and PPT Pauli channels to PPT Pauli channels, so `B_κ` is mapped onto `B_{κ'}`. This
is the bookkeeping that lets stabilizer protocols act on any qubits of a register (in the paper
it is implicit, since `B_n` is defined for `n` labelled qubits).

## Main statements

* `BoundMagic.relabelMat_mul_pauli`: `P_e σ_v P_eᴴ = σ_{e(v)}`.
* `BoundMagic.relabel_mem_boundSet`: `ρ ∈ B_κ` implies `P_e ρ P_eᴴ ∈ B_{κ'}`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- The permutation matrix `|s⟩ ↦ |s ∘ e.symm⟩` of a relabelling `e : κ ≃ κ'` of qubits. -/
def relabelMat (e : κ ≃ κ') : Matrix (κ' → F2) (κ → F2) ℂ :=
  Matrix.of fun t s => if s = t ∘ e then 1 else 0

/-- The relabelled Pauli label. -/
def relabelSymp (e : κ ≃ κ') (v : Symp κ F2) : Symp κ' F2 :=
  Symp.mk (Symp.x v ∘ e.symm) (Symp.z v ∘ e.symm)

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem relabelSymp_symm (e : κ ≃ κ') (v : Symp κ F2) :
    relabelSymp e.symm (relabelSymp e v) = v := by
  refine Symp.ext_xz ?_ ?_ <;> funext i <;> simp [relabelSymp]

omit [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem relabelSymp_symm' (e : κ ≃ κ') (w : Symp κ' F2) :
    relabelSymp e (relabelSymp e.symm w) = w := by
  refine Symp.ext_xz ?_ ?_ <;> funext i <;> simp [relabelSymp]

/-- The relabelling of Pauli labels as an equivalence. -/
def relabelSympEquiv (e : κ ≃ κ') : Symp κ F2 ≃ Symp κ' F2 where
  toFun := relabelSymp e
  invFun := relabelSymp e.symm
  left_inv := relabelSymp_symm e
  right_inv := relabelSymp_symm' e

omit [Fintype κ'] [DecidableEq κ'] in
theorem relabelMat_mul_mul_conjTranspose_apply (e : κ ≃ κ') (A : QubitOp κ) (t t' : κ' → F2) :
    (relabelMat e * A * (relabelMat e)ᴴ) t t' = A (t ∘ e) (t' ∘ e) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, relabelMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (t' ∘ e)]
  · rw [Finset.sum_eq_single (t ∘ e)] <;> simp (config := { contextual := true })
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq κ] in
theorem conjTranspose_relabelMat_mul (e : κ ≃ κ') :
    (relabelMat e)ᴴ * relabelMat e = 1 := by
  ext s s'
  simp only [Matrix.mul_apply, conjTranspose_apply, relabelMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (s ∘ e.symm)]
  · have h1 : (s ∘ e.symm) ∘ e = s := by funext i; simp
    simp only [h1, ↓reduceIte, star_one, one_mul]
    by_cases hs : s = s'
    · subst hs; simp
    · simp [hs, Ne.symm hs]
  · intro b _ hb
    have : ¬ s = b ∘ e := fun h => hb (by rw [h]; funext i; simp)
    simp [this]
  · simp

omit [DecidableEq κ'] in
theorem relabelMat_mul_conjTranspose (e : κ ≃ κ') : relabelMat e * (relabelMat e)ᴴ = 1 := by
  ext t t'
  have h := relabelMat_mul_mul_conjTranspose_apply e (1 : QubitOp κ) t t'
  rw [Matrix.mul_one] at h
  rw [h]
  have : t ∘ e = t' ∘ e ↔ t = t' :=
    ⟨fun h => by funext i; simpa using congrFun h (e.symm i), fun h => h ▸ rfl⟩
  simp only [Matrix.one_apply, this]

omit [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] in
theorem transpose_relabelMat (e : κ ≃ κ') : (relabelMat e)ᵀ = (relabelMat e)ᴴ := by
  ext s t; simp only [transpose_apply, conjTranspose_apply, relabelMat, Matrix.of_apply]
  split_ifs <;> simp

omit [DecidableEq κ] [DecidableEq κ'] in
theorem numY_relabelSymp (e : κ ≃ κ') (v : Symp κ F2) :
    Pauli.numY (relabelSymp e v) = Pauli.numY v := by
  simp only [Pauli.numY, Finset.card_filter]
  exact Fintype.sum_equiv e.symm _ _ fun i => rfl

/-- `P_e σ_v P_eᴴ = σ_{e(v)}`. -/
theorem relabelMat_mul_pauli (e : κ ≃ κ') (v : Symp κ F2) :
    relabelMat e * pauli v * (relabelMat e)ᴴ = pauli (relabelSymp e v) := by
  ext t t'
  rw [relabelMat_mul_mul_conjTranspose_apply, pauli_apply, pauli_apply, numY_relabelSymp]
  have hc : (t ∘ e = t' ∘ e + Symp.x v) ↔ (t = t' + Symp.x (relabelSymp e v)) := by
    constructor
    · intro h; funext i; simpa [relabelSymp] using congrFun h (e.symm i)
    · intro h; funext i; simpa [relabelSymp] using congrFun h (e i)
  have hd : Symp.z v ⬝ᵥ (t' ∘ e) = Symp.z (relabelSymp e v) ⬝ᵥ t' := by
    simp only [dotProduct, relabelSymp, Symp.z_mk, Function.comp]
    exact Fintype.sum_equiv e _ _ fun i => by simp
  simp only [hc, hd]

/-- Relabelling a Pauli channel output: `P_e E_p(ω) P_eᴴ = E_{p ∘ e⁻¹}(P_e ω P_eᴴ)`. -/
theorem relabelMat_pauliChannel (e : κ ≃ κ') (p : Symp κ F2 → ℝ) (ω : QubitOp κ) :
    relabelMat e * pauliChannel p ω * (relabelMat e)ᴴ =
      pauliChannel (fun w => p (relabelSymp e.symm w)) (relabelMat e * ω * (relabelMat e)ᴴ) := by
  have key : ∀ v, relabelMat e * (pauli v * ω * pauli v) * (relabelMat e)ᴴ =
      pauli (relabelSymp e v) * (relabelMat e * ω * (relabelMat e)ᴴ) *
        pauli (relabelSymp e v) := by
    intro v
    rw [← relabelMat_mul_pauli]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (relabelMat e)ᴴ (relabelMat e), conjTranspose_relabelMat_mul,
      Matrix.one_mul, ← Matrix.mul_assoc (relabelMat e)ᴴ (relabelMat e),
      conjTranspose_relabelMat_mul, Matrix.one_mul]
  simp only [pauliChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, key]
  exact Fintype.sum_equiv (relabelSympEquiv e) _ _ fun v => by
    simp [relabelSympEquiv, relabelSymp_symm]

theorem IsPPTPauli.relabel (e : κ ≃ κ') {p : Symp κ F2 → ℝ} (hp : IsPPTPauli p) :
    IsPPTPauli (fun w => p (relabelSymp e.symm w)) where
  nonneg w := hp.nonneg _
  sum_eq_one := by
    rw [← hp.sum_eq_one]
    exact Fintype.sum_equiv (relabelSympEquiv e).symm _ _ fun w => rfl
  ppt := by
    have h := hp.ppt.conj_comp (relabelMat e) (relabelMat e)ᴴ
    refine (funext fun X => ?_ : (fun X => (pauliChannel (fun w => p (relabelSymp e.symm w))
      X)ᵀ) = fun X => relabelMat e * (pauliChannel p ((relabelMat e)ᴴ * X *
        (relabelMat e)ᴴᴴ))ᵀ * (relabelMat e)ᴴ) ▸ h
    have hX : X = relabelMat e * ((relabelMat e)ᴴ * X * relabelMat e) * (relabelMat e)ᴴ := by
      simp only [← Matrix.mul_assoc, relabelMat_mul_conjTranspose, Matrix.one_mul]
      rw [Matrix.mul_assoc, relabelMat_mul_conjTranspose, Matrix.mul_one]
    conv_lhs => rw [hX, ← relabelMat_pauliChannel]
    rw [conjTranspose_conjTranspose, transpose_mul, transpose_mul, transpose_relabelMat,
      ← transpose_relabelMat, transpose_transpose, transpose_relabelMat]
    simp only [Matrix.mul_assoc]

/-- Relabelling the qubits maps `B_κ` into `B_{κ'}`. -/
theorem relabel_mem_boundSet (e : κ ≃ κ') {ρ : QubitOp κ} (hρ : ρ ∈ boundSet κ) :
    relabelMat e * ρ * (relabelMat e)ᴴ ∈ boundSet κ' := by
  have himg : conjLin (relabelMat e) '' pptOutputs κ ⊆ pptOutputs κ' := by
    rintro _ ⟨_, ⟨p, ω, hp, hω, rfl⟩, rfl⟩
    exact ⟨_, _, hp.relabel e, hω.conj (conjTranspose_relabelMat_mul e),
      relabelMat_pauliChannel e p ω⟩
  have : conjLin (relabelMat e) ρ ∈ conjLin (relabelMat e) '' boundSet κ := ⟨ρ, hρ, rfl⟩
  rw [boundSet, LinearMap.image_convexHull] at this
  exact convexHull_mono himg this

end BoundMagic
