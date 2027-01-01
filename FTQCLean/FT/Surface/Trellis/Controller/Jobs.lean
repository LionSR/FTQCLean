/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Fold
import FTQCLean.FT.Surface.Prepared.Jobs

/-!
# Using the same one-report circuit at every preparation size

The job fixes the patch, the desired initial offsets and the physical
location alphabet. Strip updates do not depend on the distance of
a later stage. Folded jobs retain the final physical layer.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Job

variable {K : ℕ} {A B : Type}

noncomputable def onlineSupply : (j : Job K A B) → Trellis.Supply (proof j)
  | .inl (_, x) => Kind.onlineSupply _ (purpose x)
  | .inr (_, i, p, false) => (wide i).onlineSupply p
  | .inr (_, i, p, true) => (tall i).onlineSupply p

variable {Ω : Type}

/-- The recipe supplies only the location alphabet. There is no
model, residual frame or failure predicate in the physical draw. -/
noncomputable def onlineSquare (m : ℕ) : (x : Kind) → (Ω → Finset (x.prepare m).Event) →
    (Ω → (x.prepare m).Event → Stamp) → Ω → Draw (Initialization.Square m)
  | .basis p, f, l, ω => (square m).onlineDraw p ((square m).draw f l ω)
  | .y, f, l, ω =>
    ((square m).onlineDraw true (Fold.input f l ω)).map (Fold.finish (Fold.after f l ω))

noncomputable def onlineJob : (j : Job K A B) → (Ω → Finset (circuit j).Event) →
    (Ω → (circuit j).Event → Stamp) → Ω → Draw (Initialization.Block (Shape j))
  | .inl (_, x) => onlineSquare (K + 1) (purpose x)
  | .inr (_, i, p, false) => fun f l ω => (wide i).onlineDraw p ((wide i).draw f l ω)
  | .inr (_, i, p, true) => fun f l ω => (tall i).onlineDraw p ((tall i).draw f l ω)

theorem onlineJob_eq (j : Job K A B) (f : Ω → Finset (circuit j).Event)
    (l : Ω → (circuit j).Event → Stamp) (ω : Ω) :
    onlineJob j f l ω = (onlineSupply j).run f l ω := by
  rcases j with ⟨_, x⟩|⟨_, i, p, _|_⟩
  · have h (kind : Kind) (u : Ω → Finset (kind.prepare (K + 1)).Event)
        (v : Ω → (kind.prepare (K + 1)).Event → Stamp) :
        onlineSquare (K + 1) kind u v ω = (Kind.onlineSupply _ kind).run u v ω := by
      rcases kind with ⟨_|_⟩|_ <;> rfl
    exact h (purpose x) f l
  · rfl
  · rfl

end Job

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
