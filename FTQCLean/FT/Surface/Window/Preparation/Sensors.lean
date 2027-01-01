/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.PortLayer
import FTQCLean.FT.Surface.Initialization.Ledger

/-!
# Identifying the actual readout occurrences

Every terminal ancilla reading of a Z or X beat has its own
physical occurrence. The observation map places exactly one tape
bit there and zero away from these readouts.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Patch

open Memory.Extraction (zBeat xBeat)

section Formation

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Patch P X Z)

def sensors : Sensor P X Z ↪ G.Location where
  toFun
    | .inl (i, c) => .inl ⟨(i, zBeat Memory.Extraction.last), Sum.inl c⟩
    | .inr (i, c) => .inl ⟨(i, xBeat Memory.Extraction.last), Sum.inl c⟩
  inj' := by
    rintro (⟨i, c⟩|⟨i, c⟩) (⟨j, a⟩|⟨j, a⟩) h
    all_goals
      have u := Sigma.mk.inj (Sum.inl.inj h)
      obtain ⟨rfl, e⟩ := Prod.mk.inj u.1
    · obtain rfl := Sum.inl.inj (eq_of_heq u.2)
      rfl
    · contradiction
    · contradiction
    obtain rfl := Sum.inl.inj (eq_of_heq u.2)
    rfl

end Formation

variable {P X Z : Type} [Fintype P] {E : Type} (f : Sensor P X Z ↪ E) (w : Tape P X Z)

theorem at_z (i : Fin (Fintype.card P + 1)) (c : Z) :
    emitted f w (f (.inl (i, c))) = (w i).1 c :=
  f.injective.extend_apply _ _ _

theorem at_x (i : Fin (Fintype.card P + 1)) (c : X) :
    emitted f w (f (.inr (i, c))) = (w i).2 c :=
  f.injective.extend_apply _ _ _

theorem quiet_site {a : E} (h : ¬ ∃ s, f s = a) : emitted f w a = 0 :=
  Function.extend_apply' _ _ _ h

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
