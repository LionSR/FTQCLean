/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromePauli

/-!
# An ancilla read fault changes the reported syndrome

Flip the measurement wire just before destructive readout. The circuit
returns the opposite report with the unmodified projected state. Both
claims are branch matrix identities, including for zero-weight reports.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P C : Type} [Fintype P] [Fintype C]

def readFault (δ : C → F2) : Draw P C
  | .inl c, .inr (.inr _) => ((δ c, 0), 0)
  | _, _ => 0

namespace Scan

variable (S : Scan P C) (δ : C → F2)

private theorem pre_read (a : Pulse) (h : a ≠ last) :
    S.hit (readFault δ) a = 0 := by
  have z (w : C ⊕ P) : readFault δ w a = 0 := by
    rcases a with _|t|u
    · cases w <;> rfl
    · cases w <;> rfl
    · exact (h rfl).elim
  have g (w : C ⊕ P) : S.mark (readFault δ) a w = 0 := by simp [mark, z]
  simp [hit, g]
  rfl

theorem read_frame : S.frame (readFault δ) = ⟨0, 0, δ, 0⟩ := by
  have h (ts : List Color) : S.track (readFault δ) ts = 0 := by
    induction ts with
    | nil => rw [track, pre_read _ _ _ (by decide), Frame.update_zero]
    | cons t ts ih =>
      rw [track, pre_read _ _ _ (by simp [link, last]), Frame.update_zero, ih]
  have l : S.hit (readFault δ) last = ⟨0, 0, δ, 0⟩ := by
    have e (w : C ⊕ P) := (S.endpoint_marks (readFault δ) w).2
    simp only [hit, e, readFault]
    rfl
  rw [frame, h, l]
  change (⟨0 + 0, 0 + 0 + S.checkᵀ *ᵥ 0, 0 + δ + S.check *ᵥ 0,
    0 + (0 : P → F2) ⬝ᵥ 0 + (0 : C → F2) ⬝ᵥ (0 + δ + S.check *ᵥ 0)⟩ : Frame P C) = _
  simp

variable [DecidableEq P] [DecidableEq C]

theorem read_record (s : C → F2) : S.record (readFault δ) s = project S.check (s + δ) := by
  rw [record_eq, read_frame]
  simp [bitSign]

theorem read_recordX (s : C → F2) : S.recordX (readFault δ) s = xMeas S.check (s + δ) := by
  rw [recordX_eq, read_frame]
  simp [bitSign]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
