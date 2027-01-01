/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.ReadMark

/-!
# Two component calculations on the elementary extraction circuit

An X-only mark at either port of the rotated scan does not add
to its Z component. A Z-only mark in the ordinary scan has no
X component. At its last beat we allow arbitrary ancilla flips.
Both claims use the physical slots of each CNOT and idle.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P C : Type} [Fintype P] [Fintype C] (S : Scan P C) (g : Draw P C)

theorem rotated (h : ∀ w t, (g w t).1.2 = 0 ∧ (g w t).2.2 = 0) :
    (S.frame g).z = 0 := by
  have hit (a : Memory.Extraction.Pulse) :
      (S.hit g a).dz = 0 ∧ (S.hit g a).az = 0 := by
    have e (w : C ⊕ P) : (S.mark g a w).2 = 0 := by
      simp only [Scan.mark]
      split
      · exact (h _ _).2
      exact (h _ _).1
    exact ⟨funext fun q => e (.inr q), funext fun c => e (.inl c)⟩
  have track (ts : List Color) : (S.track g ts).z = 0 := by
    induction ts with
    | nil =>
      simp only [Scan.track, Frame.update, (hit _).1, (hit _).2, Matrix.mulVec_zero, add_zero]
      rfl
    | cons t ts ih =>
      simp only [Scan.track, Frame.update, (hit _).1, (hit _).2, Matrix.mulVec_zero, add_zero, ih]
  simp only [Scan.frame, Frame.update, track, (hit _).1, (hit _).2, Matrix.mulVec_zero, add_zero]

theorem ordinary (δ : C → F2)
    (h : ∀ w t, t ≠ last → (g w t).1.1 = 0 ∧ (g w t).2.1 = 0)
    (data : ∀ q, (g (.inr q) last).1.1 = 0)
    (anc : ∀ c, (g (.inl c) last).1.1 = δ c) :
    (S.frame g).x = 0 ∧ (S.frame g).flip = δ := by
  have hit (a : Memory.Extraction.Pulse) (ne : a ≠ last) :
      (S.hit g a).dx = 0 ∧ (S.hit g a).ax = 0 := by
    have e (w : C ⊕ P) : (S.mark g a w).1 = 0 := by
      simp only [Scan.mark]
      split
      · exact (h _ _ ne).2
      exact (h _ _ ne).1
    exact ⟨funext fun q => e (.inr q), funext fun c => e (.inl c)⟩
  have track (ts : List Color) :
      (S.track g ts).x = 0 ∧ (S.track g ts).flip = 0 := by
    induction ts with
    | nil =>
      obtain ⟨a,d⟩ := hit first (by decide)
      simp only [Scan.track, Frame.update, a, d, Matrix.mulVec_zero, add_zero]
      exact ⟨rfl,rfl⟩
    | cons t ts ih =>
      obtain ⟨a,d⟩ := hit (Memory.Extraction.link t) (by simp [Memory.Extraction.link, last])
      simp only [Scan.track, Frame.update, a, d, Matrix.mulVec_zero, add_zero]
      exact ih
  have d : (S.hit g last).dx = 0 := funext fun q => data q
  have e : (S.hit g last).ax = δ := funext fun c => anc c
  simp [Scan.frame, Frame.update, d, e, (track _).1, (track _).2]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
