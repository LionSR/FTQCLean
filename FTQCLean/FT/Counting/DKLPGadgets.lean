/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Gates

/-!
# Two gadget identities of the universal gate set

Dennis, Kitaev, Landahl and Preskill complete a universal gate set on the surface code
(arXiv:quant-ph/0110143, §9) from Clifford operations and prepared ancillas. This file records two
algebraic facts used there.

* The controlled-`iY` is the product of a controlled-`Z` and a controlled-NOT, and so equals
  `(I ⊗ H) Λ(X) (I ⊗ H) Λ(X)` (§9, the identity `Λ(iY) = Λ(ZX)`).
* The Toffoli ancilla `∑_{abc} (-1)^{abc} |abc⟩` is a `+1` eigenvector of `Λ(Z)₁₂ X₃` (§9, the
  ancilla preparation by measuring `Λ(Z)₁₂ X₃` and its cyclic permutations).
-/

namespace DKLPGadgets

open Clifford Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The controlled-`iY` on control `a` and target `b`: the target bit is flipped when the control
is set, with the sign `(-1)^{a b'}` of the new target bit (DKLP §9). -/
def controlledIY (a b : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s =>
    if s' = Function.update s b (s b + s a) then (-1 : ℂ) ^ ((s' a).val * (s' b).val) else 0

/-- `Λ(iY) = Λ(Z) Λ(X)` (DKLP §9). -/
theorem controlledIY_eq (a b : ι) : controlledIY a b = cz a b * cnot a b := by
  ext t s
  simp only [controlledIY, cz, cnot, of_apply, diagonal_mul]
  split_ifs <;> simp

/-- `Λ(iY) = (I ⊗ H) Λ(X) (I ⊗ H) Λ(X)` (DKLP §9). -/
theorem controlledIY_eq_hadamard (a b : ι) (h : a ≠ b) :
    controlledIY a b = hadamard b * cnot a b * hadamard b * cnot a b := by
  rw [controlledIY_eq, cz_eq a b h]

/-- The bit flip on the qubit `j`. -/
def flip (j : ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = Function.update s j (s j + 1) then 1 else 0

/-- The unnormalized Toffoli ancilla `∑_{abc} (-1)^{abc} |abc⟩` on three qubits (DKLP §9). -/
def toffoliAncilla : (Fin 3 → F2) → ℂ := fun s => (-1 : ℂ) ^ ((s 0).val * (s 1).val * (s 2).val)

theorem flip_mulVec (j : ι) (v : (ι → F2) → ℂ) (t : ι → F2) :
    (flip j *ᵥ v) t = v (Function.update t j (t j + 1)) := by
  have h2 : ∀ x : F2, x + 1 + 1 = x := by decide
  rw [mulVec, dotProduct, Finset.sum_eq_single (Function.update t j (t j + 1))]
  · simp [flip, h2]
  · intro s _ hs
    have hne : t ≠ Function.update s j (s j + 1) := by
      rintro rfl
      apply hs
      ext i
      by_cases hi : i = j
      · subst hi
        simp [h2]
      · simp [hi]
    simp [flip, hne]
  · simp

/-- The Toffoli ancilla is a `+1` eigenvector of `Λ(Z)₁₂ X₃` (DKLP §9). -/
theorem cz_flip_toffoliAncilla :
    (cz 0 1 * flip (2 : Fin 3)) *ᵥ toffoliAncilla = toffoliAncilla := by
  ext t
  rw [← mulVec_mulVec, cz, mulVec_diagonal, flip_mulVec]
  simp only [toffoliAncilla, Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
    Function.update_of_ne, ← pow_add]
  generalize t 0 = x
  generalize t 1 = y
  generalize t 2 = z
  have key : ∀ x y z : F2, (x.val * y.val + x.val * y.val * (z + 1).val) % 2 =
      x.val * y.val * z.val % 2 := by decide
  rw [neg_one_pow_eq_pow_mod_two, key, ← neg_one_pow_eq_pow_mod_two]

end DKLPGadgets
