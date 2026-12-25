/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels

/-!
# Signed permutation matrices on qubits

The matrix `spMat σ f` sends the basis vector `|s⟩` to `(-1)^{f s} |σ s⟩`. The Pauli `X` and `Z`
gates, the controlled-`Z`, controlled-`NOT`, swap, controlled-controlled-`Z` and
controlled-swap gates are of this form, and products of such matrices are computed on the data
`(σ, f)` (`spMat_mul`). Identities between products of these gates on a fixed register then
reduce to identities between functions on the basis states, which are decidable.
-/

open Matrix

namespace Clifford

namespace SignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed permutation matrix sending `|s⟩` to `(-1)^{f s} |σ s⟩`. -/
def spMat (σ : (ι → F2) → (ι → F2)) (f : (ι → F2) → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun t s => if t = σ s then (-1 : ℂ) ^ (f s).val else 0

theorem neg_one_pow_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  fin_cases a <;> fin_cases b
  · change (-1 : ℂ) ^ 0 = (-1) ^ 0 * (-1) ^ 0; norm_num
  · change (-1 : ℂ) ^ 1 = (-1) ^ 0 * (-1) ^ 1; norm_num
  · change (-1 : ℂ) ^ 1 = (-1) ^ 1 * (-1) ^ 0; norm_num
  · change (-1 : ℂ) ^ 0 = (-1) ^ 1 * (-1) ^ 1; norm_num

theorem val_mul (a b : F2) : (a * b).val = a.val * b.val := by
  fin_cases a <;> fin_cases b <;> rfl

/-- **Products of signed permutation matrices.** -/
theorem spMat_mul (σ τ : (ι → F2) → (ι → F2)) (f g : (ι → F2) → F2) :
    spMat σ f * spMat τ g = spMat (σ ∘ τ) (fun s => f (τ s) + g s) := by
  ext t s
  simp only [spMat, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (τ s) (fun u _ hu => by simp [hu])
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases h : t = σ (τ s) <;> simp [h, neg_one_pow_add]

omit [DecidableEq ι] in
theorem spMat_congr {σ σ' : (ι → F2) → (ι → F2)} {f f' : (ι → F2) → F2}
    (h : ∀ s, σ s = σ' s ∧ f s = f' s) : spMat σ f = spMat σ' f' := by
  ext t s
  simp [spMat, (h s).1, (h s).2]

omit [DecidableEq ι] in
theorem spMat_id : spMat (id : (ι → F2) → (ι → F2)) (fun _ => 0) = 1 := by
  ext t s
  simp [spMat, Matrix.one_apply]

omit [DecidableEq ι] in
/-- A signed permutation matrix of an involution with an invariant sign is Hermitian. -/
theorem spMat_conjTranspose {σ : (ι → F2) → (ι → F2)} {f : (ι → F2) → F2}
    (hσ : ∀ s, σ (σ s) = s) (hf : ∀ s, f (σ s) = f s) : (spMat σ f)ᴴ = spMat σ f := by
  ext t s
  simp only [conjTranspose_apply, spMat, Matrix.of_apply]
  by_cases h : s = σ t
  · subst h
    simp [hσ, hf]
  · have h' : ¬ t = σ s := fun h' => h (by rw [h', hσ])
    simp only [h, h', ↓reduceIte, star_zero]

/-! ### The gates as signed permutation matrices -/

theorem toMatrix_X_sp (j : ι) :
    Pauli.toMatrix (Pauli.X j) = spMat (fun s => s + Pi.single j 1) (fun _ => 0) := by
  ext t s
  simp [spMat, Pauli.toMatrix_X_apply]

theorem toMatrix_Z_sp (j : ι) :
    Pauli.toMatrix (Pauli.Z j) = spMat id (fun s => s j) := by
  ext t s
  simp [spMat, Pauli.toMatrix_Z_apply]

omit [DecidableEq ι] in
theorem cz_sp (a b : ι) : cz a b = spMat id (fun s => s a * s b) := by
  ext t s
  by_cases h : t = s
  · subst h; simp [spMat, cz, val_mul]
  · simp [spMat, cz, h]

omit [DecidableEq ι] in
theorem ccz_sp (a b c : ι) : ccz a b c = spMat id (fun s => s a * s b * s c) := by
  ext t s
  by_cases h : t = s
  · subst h; simp [spMat, ccz, val_mul]
  · simp [spMat, ccz, h]

theorem cnot_sp (c t : ι) :
    cnot c t = spMat (fun s => Function.update s t (s t + s c)) (fun _ => 0) := by
  ext t' s
  simp [spMat, cnot]

theorem swap_sp (a b : ι) : swap a b = spMat (fun s => s ∘ Equiv.swap a b) (fun _ => 0) := by
  ext t s
  simp [spMat, swap]

/-- The controlled-swap gate: it swaps the qubits `a` and `b` when the qubit `r` is set. -/
def cswap (r a b : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  spMat (fun s => if s r = 1 then s ∘ Equiv.swap a b else s) (fun _ => 0)

end SignedPerm

end Clifford
