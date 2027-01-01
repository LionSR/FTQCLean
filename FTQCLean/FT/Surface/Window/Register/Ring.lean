/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Open

/-!
# A rolling buffer of actual reports

The register at step i starts with the predecessor of report i.
A virtual predecessor and the missing suffix beyond the last
measurement are zero. Each advance takes one new word. Neither
the fill nor the advance reads a fitted or true fault label.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window


namespace Detector

variable {P Q : Type} {T b : ℕ}

abbrev Queue (Q : Type) (b : ℕ) := Fin (b + 2) → Q → F2

def stream (r : Fin (T + 1) → Q → F2) : ℕ → Q → F2
  | 0 => 0
  | j + 1 => if h : j < T + 1 then r ⟨j, h⟩ else 0

def slice (r : Fin (T + 1) → Q → F2) (b i : ℕ) : Queue Q b :=
  fun j => stream r (i + j.val)

def slide (w : Queue Q b) (fresh : Q → F2) : Queue Q b :=
  fun j => if h : j.val + 1 < b + 2 then w ⟨j.val + 1, h⟩ else fresh

theorem slide_slice (r : Fin (T + 1) → Q → F2) (b i : ℕ) :
    slide (slice r b i) (stream r (i + b + 2)) = slice r b (i + 1) := by
  funext j
  simp only [slide, slice]
  split <;> exact congrArg (stream r) (by omega)

theorem first_word (r : Fin (T + 1) → Q → F2) (b : ℕ) :
    slice r b 0 ⟨1, by omega⟩ = r 0 := by
  simp [slice, stream]

variable [Fintype P] [Fintype Q] [DecidableEq Q] (H : Matrix Q P F2) (known : Bool)

def rows (T i : ℕ) (w : Queue Q b) (j : (band H known T).Rows i b) :=
  let a := j.val.1.val - i
  have hi : i ≤ j.val.1.val ∧ j.val.1.val < i + b + 1 := j.property
  if use known j.val.1 then w ⟨a + 1, by omega⟩ j.val.2 + w ⟨a, by omega⟩ j.val.2 else 0

theorem rows_eq (r : Fin (T + 1) → Q → F2) (b i : ℕ) :
    rows H known T i (slice r b i) = (fun j => changes known r j.val) := by
  funext j
  have lo : i ≤ j.val.1.val := j.property.1
  simp only [rows, slice, changes, FrameDem.detect, ← Nat.add_assoc, Nat.add_sub_of_le lo]
  have now : stream r (j.val.1.val + 1) = pad r j.val.1 := by rw [stream, pad]
  rw [now]
  split
  · congr 1
    split
    · rename_i h
      rw [h]
      rfl
    rename_i h
    conv_lhs => rw [show j.val.1.val = j.val.1.val - 1 + 1 by omega, stream]
    rfl
  rfl

end Detector

end LatticeSurgery.Seam.Parallel.Initialization
