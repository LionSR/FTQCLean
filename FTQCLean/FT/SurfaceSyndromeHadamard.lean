/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeBasis

/-!
# One native layer for each X-scan boundary

During preparation the data wires perform H while the ancillas are
initialized. During readout they perform H while the ancillas are
measured. The two matrix products in the basis-change proof therefore
use the two boundary times of the same ten-pulse scan.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open HierarchyTeleportation (hadamardAll)

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

private noncomputable def inX : (w : C ⊕ P) → KrausFamily (Boundary P C w) F2
  | .inl _ => .single fun a _ => if a = 0 then 1 else 0
  | .inr _ => .single Qubit.hadamard

private noncomputable def outX : (w : C ⊕ P) → KrausFamily F2 (Boundary P C w)
  | .inl _ => ⟨F2, fun b _ a => if b = a then 1 else 0⟩
  | .inr _ => .single Qubit.hadamard

variable (S : Scan P C)

noncomputable def prepareX : Layer S.grid KrausGate (Boundary P C) (Live P C) :=
  .ofOnsite inX

noncomputable def readoutX : Layer S.grid KrausGate (Live P C) (Boundary P C) :=
  .ofOnsite outX

def readyX : S.prepareX.Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property), fun w => by rcases w with ⟨_|_, _⟩ <;> exact ()⟩

def atReadX (s : C → F2) : S.readoutX.Index :=
  ⟨fun b => False.elim (notMem_empty _ b.property), fun w => by
    rcases w with ⟨r|q, _⟩
    · exact s r
    · exact ()⟩

def readEquivX : S.readoutX.Index ≃ (C → F2) where
  toFun i j := i.2 ⟨.inl j, by simp [readoutX, Layer.ofOnsite]⟩
  invFun := S.atReadX
  right_inv _ := rfl
  left_inv i := by
    apply Prod.ext
    · exact funext fun b => False.elim (notMem_empty _ b.property)
    · funext w
      rcases w with ⟨_|_, _⟩ <;> rfl

noncomputable def startX : Matrix (C ⊕ P → F2) (P → F2) ℂ :=
  (S.prepareX.kraus KrausGate.ev S.readyX).submatrix id label

noncomputable def finishX (s : C → F2) : Matrix (P → F2) (C ⊕ P → F2) ℂ :=
  (S.readoutX.kraus KrausGate.ev (S.atReadX s)).submatrix label id

theorem startX_eq : S.startX = S.start * hadamardAll := by
  ext w x
  have h (y : P → F2) : w = Sum.elim (0 : C → F2) y ↔
      (∀ j, w (.inl j) = 0) ∧ y = fun q => w (.inr q) := by
    rw [eq_comm, pack_eq, funext_iff]
    exact and_congr (forall_congr' fun _ => eq_comm) Iff.rfl
  rw [startX, Matrix.submatrix_apply, Matrix.mul_apply]
  erw [Layer.kraus_ofOnsite (Γ := S.grid) (G := KrausGate) KrausGate.ev inX,
    piKronecker_apply, Fintype.prod_sum_type]
  change (∏ j, if w (.inl j) = 0 then (1 : ℂ) else 0) *
    (∏ q, Qubit.hadamard (w (.inr q)) (x q)) = _
  simp only [start_apply, h, Fintype.prod_boole, onsite_h, piKronecker_apply]
  split_ifs with e <;> simp [e]

theorem finishX_eq (s : C → F2) : S.finishX s = hadamardAll * S.finish s := by
  ext y w
  have h (x : P → F2) : Sum.elim s x = w ↔
      (∀ j, s j = w (.inl j)) ∧ x = fun q => w (.inr q) := by
    rw [pack_eq, funext_iff]
  rw [finishX, Matrix.submatrix_apply, Matrix.mul_apply]
  erw [Layer.kraus_ofOnsite (Γ := S.grid) (G := KrausGate) KrausGate.ev outX,
    piKronecker_apply, Fintype.prod_sum_type]
  change (∏ j, if s j = w (.inl j) then (1 : ℂ) else 0) *
    (∏ q, Qubit.hadamard (y q) (w (.inr q))) = _
  simp only [finish_apply, h, Fintype.prod_boole, onsite_h, piKronecker_apply]
  split_ifs with e <;> simp [e]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
