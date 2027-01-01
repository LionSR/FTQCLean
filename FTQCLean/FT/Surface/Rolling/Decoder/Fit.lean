/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Machine
import FTQCLean.FT.Surface.Trellis.Preparation.Trace

/-!
# A window fit for a known initial syndrome

Compare on the actual measured rows, including the first one.
With known initial stabilizers, fitting the detector changes
through a cut is equivalent to matching the raw reports there.
The unmeasured last data column has no constraint.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)

abbrev chart (H : Matrix Q P F2) (T : ℕ) := Detector.band H true T

def Tracks (n : ℕ) (g : Fault P Q T → F2) : Prop :=
  ∀ j : Fin (T + 1), j.val < n → FrameDem.record H g j.castSucc = r j

theorem tracks_iff (n : ℕ) (g : Fault P Q T → F2) :
    Tracks H r n g ↔ (chart H T).Fits n (Detector.changes true r) g := by
  constructor
  · intro e
    rintro ⟨j,c⟩ hj
    change j.val < n at hj
    rw [Detector.row, Detector.changes]
    split
    · rename_i h
      have t : j.val ≤ T := h.1
      have eq (i : Fin (T + 2)) (h₁ : i.val ≤ T) (h₂ : i.val < n) :
          FrameDem.record H g i = Detector.pad r i := by
        rw [Detector.pad, dite_eq_left (show i.val < T + 1 by omega)]
        exact e ⟨i.val, by omega⟩ h₂
      simp only [detect, eq j t hj]
      split
      · rfl
      rw [eq _ (by simp; omega) (by simp; omega)]
    rfl
  intro e j
  induction j using Fin.induction with
  | zero =>
    intro h
    funext c
    have a := e (0, c) h
    rw [Detector.row, Detector.changes, ite_eq_left (by simp [Detector.use]),
      ite_eq_left (by simp [Detector.use])] at a
    simpa [detect, Detector.pad] using a
  | succ j ih =>
    intro h
    funext c
    have a := e (j.succ.castSucc, c) h
    have u : Detector.use true j.succ.castSucc := ⟨by simp, Or.inl rfl⟩
    rw [Detector.row, Detector.changes, ite_eq_left u, ite_eq_left u] at a
    have b := ih (by simp at h ⊢; omega)
    change FrameDem.record H g j.succ.castSucc c + FrameDem.record H g j.castSucc.castSucc c =
      Detector.pad r j.succ.castSucc c + Detector.pad r j.castSucc.castSucc c at a
    rw [b] at a
    have z (v : Fin (T + 1)) : Detector.pad r v.castSucc = r v := by
      simp only [Detector.pad, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
    rw [z, z] at a
    exact add_right_cancel a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
