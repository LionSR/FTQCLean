/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameTransfer
import FTQCLean.Machine.Transport.Array.Affine
import FTQCLean.Machine.Transport.CodeTests.Resolution

/-!
# Corrected transfer on a tested subspace

A decoder need only agree with an affine map on its commutation
signs against the tested labels. On that subspace the full corrected
channel is recovered by following one parity of the measured word
per Pauli, with a terminal Z sign on the discarded bits.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {δ A : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {f : δ ↪ A} {h : AffineFrame δ A} {V : Submodule F2 (Symp δ F2)}
  {F : List F2 → Outside f → Pauli δ}

/-- The actual frame, with all bits available to the decoder, may differ
from the affine prediction by any Pauli commuting with the tested labels. -/
def AffineFrame.AgreesOn (h : AffineFrame δ A) (V : Submodule F2 (Symp δ F2))
    (F : List F2 → Outside f → Pauli δ) : Prop :=
  ∀ r b, (F r b).toSymp - h.predict f r b ∈ Symp.dual V

/-- Channel including the final Pauli correction after reading the record. -/
noncomputable abbrev corrected (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) :=
  (dataFamily m g f a univ).unframe fun i => F (List.ofFn i.1.val) i.2

omit [DecidableEq δ] in
theorem AffineFrame.AgreesOn.sign (ha : h.AgreesOn V F) {v : Symp δ F2} (hv : v ∈ V)
    (r : List F2) (b : Outside f) :
    (-1 : ℂ) ^ (Symp.form (F r b).toSymp v).val =
      (-1 : ℂ) ^ (Symp.form (response h.bit r) v).val *
      (-1 : ℂ) ^ (Symp.form (h.terminal f b) v).val := by
  have he := Symp.mem_dual.mp (ha r b) v hv
  rw [Symp.form_comm, map_sub, LinearMap.sub_apply, sub_eq_zero] at he
  rw [he, AffineFrame.predict, map_add, LinearMap.add_apply, add_comm, F2.neg_one_pow_val_add]

theorem AffineFrame.AgreesOn.adjoint (ha : h.AgreesOn V F) {P : Pauli δ} (hp : P.toSymp ∈ V)
    (m : FlatCircuit A) (g : δ ↪ A) (a : A → F2) :
    (corrected m g f a F).adjoint.map (toMatrix P) =
      (initAncilla g a)ᴴ * m.parityPull h.bit P.toSymp (toMatrix (h.observable f P)) *
        initAncilla g a := by
  rw [corrected, adjoint_unframe, parityPull_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  let S := (univ : Finset (Fin m.numMeas → F2))
  let K := fun i : S × Outside f => dataOp (m.branchOp i.1.val) g f a (pad f i.2)
  change (∑ i : S × Outside f,
    (-1 : ℂ) ^ (Symp.form (F (List.ofFn i.1.val) i.2).toSymp P.toSymp).val •
      ((K i)ᴴ * toMatrix P * K i)) = _
  rw [Fintype.sum_prod_type, ← sum_attach S]
  refine sum_congr rfl fun r _ => ?_
  simp only [K, ha.sign hp, mul_smul, ← Finset.smul_sum]
  rw [resolve_observable g f a (m.branchOp r.val) (h.observable_init f P)]

theorem AffineFrame.AgreesOn.transfer (ha : h.AgreesOn V F) {P : Pauli δ}
    (hp : P.toSymp ∈ V) (m : FlatCircuit A) (g : δ ↪ A) (a : A → F2) (R : Pauli δ) :
    (corrected m g f a F).transfer (toMatrix P) (toMatrix R) =
      basisTrace g a (m.parityPull h.bit P.toSymp (toMatrix (h.observable f P)) *
        (placeData g (toMatrix R))ᴴ) := by
  rw [KrausFamily.transfer, ha.adjoint hp, Matrix.mul_assoc,
    ← placeData_initAncilla, ← placeData_adjoint, ← Matrix.mul_assoc,
    Matrix.mul_assoc (initAncilla g a)ᴴ, compress_initAncilla]
  rfl

end AtomArray.Transport
