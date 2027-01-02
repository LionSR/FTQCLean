/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.GateMatrices
import FTQCLean.Clifford.Matrix.Group

/-!
# Permutation matrices of maps of bit strings

`Clifford.permMat f` maps the basis vector `|s⟩` to `|f s⟩`; it and its algebra (for an involution
`f` it is unitary and Hermitian) are in `FTQCLean.Clifford.Matrix.GateMatrices`. Controlled-NOT
gates, their transversal products and the Toffoli gate are of this form.
`Clifford.permMat_mul_toMatrix` computes the action of such a gate on Pauli matrices: if an
automorphism of the Pauli group maps `x` to `f x` and leaves the phase in normal form unchanged,
then conjugation by `permMat f` implements it.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Let `φ` be an automorphism of the Pauli group that maps the `x` part by an involution `f` and
leaves the phase in normal form unchanged. Then the permutation matrix of `f` implements `φ`:
applying `φ` to the product of `P` and `X^s` shows that `f` is additive and that
`(φ P).z ⬝ᵥ f s = P.z ⬝ᵥ s`. -/
theorem permMat_mul_toMatrix {f : (ι → F2) → (ι → F2)} (hf : Function.Involutive f)
    (φ : PauliAut ι) (hx : ∀ P, (φ P).x = f P.x) (hphase : ∀ P, (φ P).phase = P.phase)
    (P : Pauli ι) : permMat f * toMatrix P = toMatrix (φ P) * permMat f := by
  ext t s
  have hmul : φ (P * ofX s) = φ P * φ (ofX s) := map_mul φ P (ofX s)
  have hs : (φ (ofX s)).x = f s := hx (ofX s)
  have hadd : f (P.x + s) = f P.x + f s := by
    rw [← hs, ← hx P, ← GenPauli.mul_x, ← hmul, hx]; rfl
  have hdot : (φ P).z ⬝ᵥ f s = P.z ⬝ᵥ s := by
    have h := congrArg GenPauli.phase hmul
    rw [hphase, GenPauli.mul_phase, GenPauli.mul_phase, hphase, hphase, hs, add_right_inj] at h
    exact (F2.toPhase_injective h).symm
  rw [permMat_mul_apply hf, mul_permMat_apply, toMatrix_apply, toMatrix_apply, hphase, hx, hdot,
    add_comm (f s), ← hadd, add_comm s]
  exact if_congr hf.eq_iff rfl rfl

end Clifford
