/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.BlockCSSProgram

/-!
# The phase-space points of a CSS state and its encoding network

A CSS state with `X` stabilizers `V` and `Z` stabilizers `V^⊥` is described, in the two-bit
model of `CSSTower.Circuit`, by its phase-space points: the symplectic vectors with `X` part in
`V` and `Z` part in `V^⊥` (Gottesman `arXiv:1310.2984v3`, Sections 5–6, where the encoded blocks
and the ancillas of the teleported gates are prepared in such states). The encoding network of a
pivot basis `D` of `V` (`CSSTower.BlockProg.encProg`) prepares the point `encPoint D t` from the
bits `t` of its preparations; this map is linear, lands in the points of the state, and reaches
every one of them.

## Main definitions

* `SingleShotBlocks.BlockCSS.cssPhase`: the phase-space points of the CSS state.
* `SingleShotBlocks.BlockCSS.encPoint`: the point prepared by the encoding network.

## Main statements

* `SingleShotBlocks.BlockCSS.encPoint_mem`: the encoding network prepares a point of the state.
* `SingleShotBlocks.BlockCSS.encPoint_eq_of_mem`: every point of the state is prepared.
-/

open Finset CSSTower CSSTower.BlockProg FTQCLean.Tower

namespace SingleShotBlocks

namespace BlockCSS

/-! ### The phase-space points of a CSS state -/

section Phase

variable {Q : Type} [Fintype Q]

/-- **The phase-space points of the CSS state** with `X` stabilizers `V` and `Z` stabilizers
`V^⊥`: the symplectic vectors with `X` part in `V` and `Z` part in `V^⊥`. -/
def cssPhase (V : LinearCode F2 Q) : Submodule F2 (Symp Q F2) :=
  V.comap Symp.x ⊓ V.dual.comap Symp.z

theorem mem_cssPhase {V : LinearCode F2 Q} {v : Symp Q F2} :
    v ∈ cssPhase V ↔ Symp.x v ∈ V ∧ Symp.z v ∈ V.dual :=
  Iff.rfl

variable [DecidableEq Q] {V : LinearCode F2 Q} (D : PivotBasis V)

theorem encX_add (x y : Q → F2) : D.encX (x + y) = D.encX x + D.encX y := by
  funext j
  have h : ∀ p, (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x p + y p else 0) =
      (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x p else 0) +
        (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then y p else 0) := fun p => by
    split_ifs <;> simp
  simp only [PivotBasis.encX, Pi.add_apply, h, sum_add_distrib]
  ring

theorem encX_smul (c : F2) (x : Q → F2) : D.encX (c • x) = c • D.encX x := by
  funext j
  simp only [PivotBasis.encX, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_ite, mul_zero]

theorem encZ_add (x y : Q → F2) : D.encZ (x + y) = D.encZ x + D.encZ y := by
  funext p
  have h : ∀ j, (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x j + y j else 0) =
      (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then x j else 0) +
        (if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then y j else 0) := fun j => by
    split_ifs <;> simp
  simp only [PivotBasis.encZ, Pi.add_apply, h, sum_add_distrib]
  ring

theorem encZ_smul (c : F2) (x : Q → F2) : D.encZ (c • x) = c • D.encZ x := by
  funext p
  simp only [PivotBasis.encZ, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_ite, mul_zero]

theorem pivIn_add (x y : Q → F2) : D.pivIn (x + y) = D.pivIn x + D.pivIn y := by
  funext q
  simp only [PivotBasis.pivIn, Pi.add_apply]
  split_ifs <;> simp

theorem pivIn_smul (c : F2) (x : Q → F2) : D.pivIn (c • x) = c • D.pivIn x := by
  funext q
  simp only [PivotBasis.pivIn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem offIn_add (x y : Q → F2) : D.offIn (x + y) = D.offIn x + D.offIn y := by
  funext q
  simp only [PivotBasis.offIn, Pi.add_apply]
  split_ifs <;> simp

theorem offIn_smul (c : F2) (x : Q → F2) : D.offIn (c • x) = c • D.offIn x := by
  funext q
  simp only [PivotBasis.offIn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The phase-space point prepared by the encoding network of `D`** from the bits `t` of its
preparations: `X` part `D.encX` of the pivot bits, `Z` part `D.encZ` of the other bits
(`toF_run_encProg_x`, `toF_run_encProg_z`). It is linear in `t`. -/
def encPoint : (Q → F2) →ₗ[F2] Symp Q F2 where
  toFun t := Symp.mk (D.encX (D.pivIn t)) (D.encZ (D.offIn t))
  map_add' t t' := by
    rw [pivIn_add, offIn_add, encX_add, encZ_add, Symp.mk_add]
  map_smul' c t := by
    rw [pivIn_smul, offIn_smul, encX_smul, encZ_smul, RingHom.id_apply, Symp.smul_mk]

theorem encPoint_apply (t : Q → F2) :
    encPoint D t = Symp.mk (D.encX (D.pivIn t)) (D.encZ (D.offIn t)) :=
  rfl

/-- The encoding network prepares a point of the CSS state. -/
theorem encPoint_mem (t : Q → F2) : encPoint D t ∈ cssPhase V :=
  ⟨D.encX_pivIn_mem t, D.encZ_offIn_mem t⟩

/-- **Every point of the CSS state is prepared** by the encoding network, from the `X` bits on
the pivots and the `Z` bits elsewhere. -/
theorem encPoint_eq_of_mem {p : Symp Q F2} (hp : p ∈ cssPhase V) :
    encPoint D (fun q => if q ∈ D.piv then Symp.x p q else Symp.z p q) = p := by
  have h1 : D.pivIn (fun q => if q ∈ D.piv then Symp.x p q else Symp.z p q) =
      D.pivIn (Symp.x p) := by
    funext q
    simp only [PivotBasis.pivIn]
    split_ifs <;> rfl
  have h2 : D.offIn (fun q => if q ∈ D.piv then Symp.x p q else Symp.z p q) =
      D.offIn (Symp.z p) := by
    funext q
    simp only [PivotBasis.offIn]
    split_ifs <;> rfl
  rw [encPoint_apply, h1, h2, D.encX_pivIn_of_mem hp.1, D.encZ_offIn_of_mem_dual hp.2,
    Symp.mk_x_z]

end Phase

end BlockCSS

end SingleShotBlocks
