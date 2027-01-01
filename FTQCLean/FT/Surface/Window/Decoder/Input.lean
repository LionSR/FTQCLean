/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Cut

/-!
# Independence of the later destructive word in the cut test

Any completion of the six raw reports gives the same cut state.
This permits a witness on the physically generated tape without
requiring a particular terminal sheet.
-/

open Finset Matrix

namespace SurfaceComputation.Window

open FrameDem

namespace Control

variable {P Q O : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype O]
  (A : Matrix Q P F2) (L : Matrix O P F2) (c : Q)

omit [Fintype Q] in
theorem raw_all (i : Fin 7) :
    raw A c i = if i = 1 then Pi.single c 1 else 0 := by
  funext q
  by_cases e : q = c
  · subst q
    rw [reports]
    split <;> simp
  have z : ∀ j, data (pulse P c) j = 0 := by intro j; ext; simp [data, pulse]
  have h : acc (pulse P c) i = 0 := by simp [acc, z]
  rw [raw, FrameDem.record, h, Matrix.mulVec_zero, zero_add, flipE]
  split_ifs <;> simp [FrameDem.flip, pulse, e]

def nextRow (r : Fin 7 → Q → F2) (s : (frame A L 5).Edge 2 → F2) : F2 :=
  (frame A L 5).residual 2 4 s (fun j => detect 5 r j.val)
    ⟨(2, c), by change 2 ≤ 2 ∧ 2 < 2 + 4 + 1; omega⟩

theorem independent (r : Fin 7 → Q → F2)
    (h : ∀ i : Fin 7, i.val < 6 → r i = raw A c i) :
    let s := ((frame A L 5).sweep accumulate 4 (detect 5 r) 2).1
    (r 0 c, r 1 c, r 2 c) = (0, 1, 0) ∧
    (detect 5 r (1, c), detect 5 r (2, c)) = (1, 1) ∧
    s ⟨(2, c), rfl⟩ = 1 ∧ nextRow A L c r s = 0 ∧ nextRow A L c r 0 = 1 := by
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have d := h 2 (by decide)
  have e₁ : detect 5 r (1, c) = y A c (1, c) := by
    change r 1 c + r 0 c = raw A c 1 c + raw A c 0 c
    rw [b, a]
  have e₂ : detect 5 r (2, c) = y A c (2, c) := by
    change r 2 c + r 1 c = raw A c 2 c + raw A c 1 c
    rw [d, b]
  have e (s : (frame A L 5).Edge 2 → F2) : nextRow A L c r s = readNext A L c s := by
    rw [nextRow, readNext, Band.residual, Band.residual]
    exact congrArg (· + _) e₂
  dsimp only
  rw [raw_causal A L 4 2 h, Band.sweep_eq, a, b, d, e₁, e₂, e, e]
  exact ⟨(handoff A L c).1, (handoff A L c).2.1, carried A L c, (handoff A L c).2.2⟩

end Control

end SurfaceComputation.Window
