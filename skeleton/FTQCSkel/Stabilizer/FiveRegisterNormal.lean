/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Stabilizer.FiveRegisterPure

/-!
# A normal form for the stabilizers of five-register codes of distance three

Gottesman (Section 8.2.2, p. 134-135) compares the `[[5, 1, 3]]_p` codes up to equivalence.
Over a field `K`, the stabilizer `V` of such a code is pure
(`FiveRegister.eq_zero_of_mem_of_weight_le_three`), so its vectors are determined by their
components `a`, `b` in `K²` at registers `0` and `1`, and the other three components are
invertible linear functions of `a` and of `b`. Invertible maps on the single registers bring `V`
to the subspace

`N(C, D) = {(a, b, a + b, a + C b, a + D b)}`

for two `2 × 2` matrices `C`, `D` such that `C`, `C - 1`, `D`, `D - 1` and `C - D` are
invertible. The single-register maps need not have determinant one, so `N(C, D)` is isotropic
for a weighted sum `∑ j, c j * ω_j` of the symplectic forms of the registers with nonzero
weights, not necessarily for the standard form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 8.2.2, p. 134-135.
-/

open Module

namespace FiveRegister

variable {K : Type*} [Field K]

/-- The component at register `j` of the vector of the normal form with parameters `a`, `b`:
`a`, `b`, `a + b`, `a + C b`, `a + D b`. -/
def normalComponent (C D : Matrix (Fin 2) (Fin 2) K) (j : Fin 5) :
    (Fin 2 → K) × (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  ![LinearMap.fst K _ _, LinearMap.snd K _ _, LinearMap.fst K _ _ + LinearMap.snd K _ _,
    LinearMap.fst K _ _ + C.mulVecLin ∘ₗ LinearMap.snd K _ _,
    LinearMap.fst K _ _ + D.mulVecLin ∘ₗ LinearMap.snd K _ _] j

/-- The parametrization `(a, b) ↦ (a, b, a + b, a + C b, a + D b)` of the normal form: the
component at a register is its pair `(x | z)`. -/
def normalMap (C D : Matrix (Fin 2) (Fin 2) K) :
    (Fin 2 → K) × (Fin 2 → K) →ₗ[K] Symp (Fin 5) K where
  toFun ab := Symp.mk (fun j => normalComponent C D j ab 0) (fun j => normalComponent C D j ab 1)
  map_add' u w := by
    apply Symp.ext_xz <;> funext j <;> simp [map_add]
  map_smul' c u := by
    apply Symp.ext_xz <;> funext j <;> simp [map_smul]

@[simp] theorem x_normalMap (C D : Matrix (Fin 2) (Fin 2) K) (ab : (Fin 2 → K) × (Fin 2 → K))
    (j : Fin 5) : Symp.x (normalMap C D ab) j = normalComponent C D j ab 0 :=
  rfl

@[simp] theorem z_normalMap (C D : Matrix (Fin 2) (Fin 2) K) (ab : (Fin 2 → K) × (Fin 2 → K))
    (j : Fin 5) : Symp.z (normalMap C D ab) j = normalComponent C D j ab 1 :=
  rfl

/-- The normal form `N(C, D) = {(a, b, a + b, a + C b, a + D b)}`. -/
def normalSubspace (C D : Matrix (Fin 2) (Fin 2) K) : Submodule K (Symp (Fin 5) K) :=
  LinearMap.range (normalMap C D)

variable [DecidableEq K]

-- SKEL unit=g8.fu_normal size=L route=purity gives the graph over registers 0 and 1; normalize
/-- **Normal form of a five-register stabilizer of distance three.** An isotropic subspace `V`
of rank four on five registers whose dual has no vector of weight below three outside it is
mapped by invertible maps on the single registers (no permutation) onto a normal form
`N(C, D)` with `C`, `C - 1`, `D`, `D - 1`, `C - D` invertible; the normal form is isotropic for
the weighted sum `∑ j, c j * ω_j` of the forms of the registers, with all `c j` nonzero. -/
theorem exists_localMap_eq_normalSubspace {V : Submodule K (Symp (Fin 5) K)}
    (hV : Symp.IsIsotropic V) (hr : finrank K V = 4)
    (hd : ∀ v ∈ Symp.dual V, Symp.weight v < 3 → v ∈ V) :
    ∃ (M : Fin 5 → Matrix (Fin 2) (Fin 2) K) (C D : Matrix (Fin 2) (Fin 2) K) (c : Fin 5 → K),
      (∀ j, (M j).det ≠ 0) ∧ V.map (Symp.localMap (Equiv.refl _) M) = normalSubspace C D ∧
      (∀ j, c j ≠ 0) ∧
      (∀ u ∈ normalSubspace C D, ∀ w ∈ normalSubspace C D,
        ∑ j, c j * Symp.localForm j u w = 0) ∧
      C.det ≠ 0 ∧ (C - 1).det ≠ 0 ∧ D.det ≠ 0 ∧ (D - 1).det ≠ 0 ∧ (C - D).det ≠ 0 := by
  sorry

end FiveRegister
