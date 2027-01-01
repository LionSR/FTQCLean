/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Bounds

/-!
# One factory's footprint independent of the program

A template contains the entire recursive tree, both alternatives,
all its leaves and every preparation job. The index of the owning
root is recovered directly from the physical reservation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace RootPlan

open Calendar (Key)

abbrev Template (K r : ℕ) := Calendar.Labels K (Relay.Tree.Ports r) (Relay.Tree.Seeds r)

def cell (n : ℕ) (j : Fin (8 * k)) : Template K r → Key K r n k
  | .inl (a, e) => .inl (.inr (j, a), e)
  | .inr (.inl (b, e)) => .inr (.inl ((j, b), e))
  | .inr (.inr ⟨.inl (a, x), e⟩) => .inr (.inr ⟨.inl (.inr (j, a), x), e⟩)
  | .inr (.inr ⟨.inr (b, i, p, false), e⟩) =>
      .inr (.inr ⟨.inr ((j, b), i, p, false), e⟩)
  | .inr (.inr ⟨.inr (b, i, p, true), e⟩) =>
      .inr (.inr ⟨.inr ((j, b), i, p, true), e⟩)

def decode : Key K r n k → Option (Fin (8 * k) × Template K r)
  | .inl (.inl _, _) => none
  | .inl (.inr (j, a), e) => some (j, .inl (a, e))
  | .inr (.inl ((j, b), e)) => some (j, .inr (.inl (b, e)))
  | .inr (.inr ⟨.inl (.inl _, _), _⟩) => none
  | .inr (.inr ⟨.inl (.inr (j, a), x), e⟩) => some (j, .inr (.inr ⟨.inl (a, x), e⟩))
  | .inr (.inr ⟨.inr ((j, b), i, p, false), e⟩) =>
      some (j, .inr (.inr ⟨.inr (b, i, p, false), e⟩))
  | .inr (.inr ⟨.inr ((j, b), i, p, true), e⟩) =>
      some (j, .inr (.inr ⟨.inr (b, i, p, true), e⟩))

theorem recover (n : ℕ) (j : Fin (8 * k)) (x : Template K r) :
    decode (cell n j x) = some (j, x) := by
  rcases x with _|_|⟨⟨a, x⟩|⟨b, i, p, _|_⟩, e⟩ <;> rfl

theorem unique {i j : Fin (8 * k)} {x y : Template K r} (h : cell n i x = cell n j y) :
    i = j ∧ x = y := by
  have g := congrArg decode h
  rw [recover, recover] at g
  exact Prod.mk.inj (Option.some.inj g)

theorem budget (K r : ℕ) :
    8 * Fintype.card (Template K r) ≤ Fintype.card (Space K r 0 1) := by
  let f : Fin (8 * 1) × Template K r → Space K r 0 1 :=
    fun u => Calendar.idOf (cell _ u.1 u.2)
  have h : Function.Injective f := by
    intro a b e
    exact Prod.ext_iff.mpr (unique (Calendar.idOf.injective e))
  simpa only [Fintype.card_prod, Fintype.card_fin, mul_one] using
    Fintype.card_le_of_injective f h

end RootPlan

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
