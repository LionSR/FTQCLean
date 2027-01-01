/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Ring

/-!
# One-pass feedback with a raw-word input port

After loading the queue each transition takes one word. The first
word of the physical record is saved once to resolve the gauge.
At the right boundary the remaining steps receive zeros.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

abbrev Store (i : ℕ) :=
  Queue Q b × (Q → F2) ×
    ((band A.H known (Fintype.card P)).Edge i → F2) × (P → F2) × (Q → F2)

def load (w : Queue Q b) : A.Store known b 0 :=
  (w, w ⟨1, by omega⟩, 0, 0)

noncomputable def advance (i : ℕ) (s : A.Store known b i) (new : Q → F2) :
    A.Store known b (i + 1) :=
  let B := band A.H known (Fintype.card P)
  let z := B.emit i b s.2.2.1 (rows A.H known _ i s.1)
  (slide s.1 new, s.2.1, B.pass i z, s.2.2.2 + A.summary (B.stamp i z))

noncomputable def drive (r : Reports P Q) : (i : ℕ) → A.Store known b i
  | 0 => A.load known b (slice r b 0)
  | i + 1 => A.advance known b i (drive r i) (stream r (i + b + 2))

theorem drive_eq (r : Reports P Q) (i : ℕ) :
    A.drive known b r i =
      (slice r b i, r 0,
        (band A.H known (Fintype.card P)).sweep A.summary b (changes known r) i) := by
  induction i with
  | zero =>
    simp only [drive, load, Detector.first_word, Band.sweep]
  | succ i ih =>
    rw [drive, ih]
    simp only [advance, Detector.slide_slice, Detector.rows_eq, Band.sweep]

def finish (s : A.Store known b (Fintype.card P + 2)) :=
  s.2.2.2.1 + A.gauge known (s.2.1 + s.2.2.2.2)

/-- The deployed rule reads the first queue and then one word per
advance, including on draws where the fit has no good guarantee. -/
noncomputable def buffered (r : Reports P Q) :=
  A.finish known b (A.drive known b r (Fintype.card P + 2))

theorem one_pass (r : Reports P Q) :
    A.buffered known b r = A.finish known b (A.drive known b r (Fintype.card P + 2)) := rfl

theorem buffered_eq (r : Reports P Q) :
    let g := (Detector.band A.H known (Fintype.card P)).decode b (Detector.changes known r)
    A.buffered known b r = final g + A.gauge known (r 0 + A.report g) := by
  have lt : ∀ v, (Detector.band A.H known (Fintype.card P)).time v < Fintype.card P + 2 := by
    rintro (⟨i, _⟩|⟨i, _⟩)
    · exact i.isLt
    exact i.isLt.trans (Nat.lt_succ_self _)
  dsimp only [buffered, finish]
  rw [drive_eq]
  dsimp only
  rw [Band.output _ _ _ _ _ lt]
  rfl

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
