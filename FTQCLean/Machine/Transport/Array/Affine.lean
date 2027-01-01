/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PauliPath
import FTQCLean.Clifford.LogicalEncoder
import FTQCLean.Machine.Transport.Array.PauliPull

/-!
# The Pauli observables of an affine output frame

The record contributes one coefficient per measured bit. Arbitrary
linear dependence on the final discarded bits is possible as well.
It contributes only Z components off the data, so the observables
still preserve the full symplectic form at the output.
-/

open Finset Matrix Pauli FlatCircuit CliffordRelabel

namespace AtomArray.Transport

/-- Binary labels of the constant term and the coefficients of an affine
Pauli frame. The coefficients on the retained atoms are ignored. -/
structure AffineFrame (δ A : Type) where
  offset : Symp δ F2
  bit : ℕ → Symp δ F2
  extra : A → Symp δ F2

namespace AffineFrame

variable {δ A : Type} [Fintype A] [DecidableEq A] [Fintype δ] (h : AffineFrame δ A) (f : δ ↪ A)

local notation "D" => Symp δ F2

/-- Contribution of the constant and discarded bits. -/
def terminal (b : Outside f) : D := h.offset + ∑ i, pad f b i • h.extra i

/-- Predicted symplectic label of the final correction. -/
def predict (r : List F2) (b : Outside f) : D := h.terminal f b + response h.bit r

/-- On discarded atoms a Z sign reproduces the classical correction. -/
def mask : D →ₗ[F2] (A → F2) :=
  LinearMap.pi fun i => if i ∈ univ.map f then 0 else Symp.form (h.extra i)

omit [Fintype A] in
theorem mask_zero (v : D) : h.mask f v ∘ f = 0 := by
  funext i
  simp [mask]

theorem terminal_form (v : D) (b : Outside f) (x : δ → F2) :
    Symp.form (h.terminal f b) v =
      Symp.form h.offset v + h.mask f v ⬝ᵥ fill f (pad f b) x := by
  simp only [terminal, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  change _ = (if i ∈ univ.map f then 0 else Symp.form (h.extra i)) v * _
  by_cases hi : i ∈ univ.map f
  · rw [ite_eq_left hi, LinearMap.zero_apply, zero_mul, pad,
      dite_eq_right (not_not.mpr hi), zero_mul]
  rw [ite_eq_right hi, fill_outside f (pad f b) x hi, mul_comm]

/-- The observable at the end of the physical schedule. -/
noncomputable def observable (P : Pauli δ) : Pauli A :=
  signed (Symp.form h.offset P.toSymp) (extP f P * ofZ (h.mask f P.toSymp))

private noncomputable def embedding : D →ₗ[F2] Symp A F2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => Symp.mk (Function.extend f (Symp.x v) 0) (Function.extend f (Symp.z v) 0)
      map_zero' := by
        change (extP f (1 : Pauli δ)).toSymp = 0
        rw [extP_one, GenPauli.toSymp_one]
      map_add' := fun u v => by simp only [map_add, extend_add, Symp.mk_add] }

private def diagonal : D →ₗ[F2] Symp A F2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => Symp.mk 0 (h.mask f v)
      map_zero' := by simp
      map_add' := fun u v => by simp }

/-- The observed labels, including signs from the discarded bits,
are tracked by an isometric embedding of binary symplectic spaces. -/
noncomputable def path : PauliPath δ A where
  live := ⊤
  label := embedding f + h.diagonal f
  form := by
    intro u _ v _
    change Symp.form (Symp.mk (Function.extend f (Symp.x u) 0)
        (Function.extend f (Symp.z u) 0) + Symp.mk 0 (h.mask f u))
      (Symp.mk (Function.extend f (Symp.x v) 0) (Function.extend f (Symp.z v) 0) +
        Symp.mk 0 (h.mask f v)) = _
    rw [Symp.mk_add, Symp.mk_add, add_zero, add_zero, Symp.form_mk, add_dotProduct,
      dotProduct_add, dotProduct_extend, dotProduct_extend, dotProduct_comm (h.mask f u),
      Function.Embedding.extend_dotProduct, Function.Embedding.extend_dotProduct,
      mask_zero, mask_zero, dotProduct_zero, dotProduct_zero, add_zero, add_zero, Symp.form_apply]

theorem tracked : (h.path f).Tracks (fun P => toMatrix (h.observable f P)) := by
  intro P
  refine Or.inr ⟨Submodule.mem_top, h.observable f P, rfl, ?_⟩
  rw [observable, toSymp_signed, GenPauli.toSymp_mul]
  rfl

/-- On a fixed discarded word this terminal observable acts by
the corresponding signed data Pauli. -/
theorem observable_init [DecidableEq δ] (P : Pauli δ) (b : Outside f) :
    toMatrix (h.observable f P) * initAncilla f (pad f b) =
      (-1 : ℂ) ^ (Symp.form (h.terminal f b) P.toSymp).val •
        (initAncilla f (pad f b) * toMatrix P) := by
  have he : toMatrix (extP f P) = placeData f (toMatrix P) := (placeData_toMatrix f P).symm
  have hd :
      toMatrix (signed (Symp.form h.offset P.toSymp) (ofZ (h.mask f P.toSymp))) *
        initAncilla f (pad f b) =
      (-1 : ℂ) ^ (Symp.form (h.terminal f b) P.toSymp).val • initAncilla f (pad f b) := by
    ext y x
    rw [mul_initAncilla, submatrix_apply, id_eq, toMatrix_signed, Matrix.smul_apply, toMatrix_apply,
      terminal_form h f P.toSymp b x, F2.neg_one_pow_val_add]
    simp [initAncilla, Matrix.one_apply, mul_ite]
  rw [toMatrix_signed, Matrix.smul_mul] at hd
  rw [observable, toMatrix_signed, map_mul, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.mul_smul, hd, he, Matrix.mul_smul, placeData_initAncilla]

end AffineFrame

end AtomArray.Transport
