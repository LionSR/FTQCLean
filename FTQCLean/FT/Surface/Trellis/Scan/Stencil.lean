/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Raw
import FTQCLean.FT.Surface.Trellis.Scan.Parity

/-!
# Physical report stencils for the three boundary conditions

Memory and the split use the first word, the growth strips keep
only old checks and the parity stream keeps the inherited checks.
All later rows use the same consecutive difference.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}

variable {P Q : Type}

def mask (old : Q → Bool) (w : Word Q) : Word Q := fun q => if old q then w q else 0

theorem standard (r : Fin (T + 2) → Word Q) : Reports id r (FrameDem.detect T r) := by
  intro i hi
  funext q
  cases i with
  | zero => simp [atTime, FrameDem.detect, input, sample]
  | succ i =>
    have le : i < T + 2 := by omega
    simp only [atTime, hi, ↓reduceDIte, FrameDem.detect, input, Nat.succ_ne_zero,
      ↓reduceIte, sample, Nat.add_sub_cancel, le, Pi.add_apply]

theorem changed [Fintype P] (H : Matrix Q P F2) (old : Q → Bool) (r : Fin (T + 2) → Word Q) :
    Reports (mask old) r (DeformDem.detect H H (fun q => old q = true) r 0 0) := by
  intro i hi
  cases i with
  | zero =>
    funext q
    simp [atTime, DeformDem.detect, input, mask, sample]
  | succ i =>
    have e := standard r _ hi
    funext q
    simpa only [atTime, hi, ↓reduceDIte, DeformDem.detect, input, Nat.succ_ne_zero,
      ↓reduceIte] using congrFun e q

def retained (w : Word (SurfaceMergeZCheck m)) : Word (SurfaceMergeZCheck m) :=
  Sum.elim (w ∘ Sum.inl) (fun _ => 0)

theorem masked (o : Tape m T) : Reports retained o (differences o) := by
  intro i hi
  cases i with
  | zero =>
    funext q
    cases q <;> rfl
  | succ i =>
    let j : Fin T := ⟨i, by omega⟩
    funext q
    have a : i < T + 1 := by omega
    simp only [atTime, hi, ↓reduceDIte, input, Nat.succ_ne_zero, ↓reduceIte, sample,
      Nat.add_sub_cancel, a, Pi.add_apply]
    change differences o (j.succ, q) = o j.succ q + o j.castSucc q
    rfl

theorem parity_port (o : Tape m T) :
    label o = bit (o 0 ∘ Sum.inr) + (seam m T).emit retained o () := by
  rw [Port.raw _ _ _ (masked o), Port.projection]
  rfl

end SurfaceComputation.Frontier
