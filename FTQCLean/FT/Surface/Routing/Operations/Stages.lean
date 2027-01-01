/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Encoder
import FTQCLean.FT.Surface.Routing.Operations.Strip

/-!
# Disjoint stages of a seed in the native address space

Keep the original dependent indices of the two rectangles at
each growth size. All encoders and rectangular strips have
their own internal wiring on those indices.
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

namespace Wiring

namespace Growing

open Relay.Ledger.Growth (First Second Before)
open Expansion.Lines (addZeros addPluses)
open Seed (firstScan secondScan)
open Bell (Pulse)

def initial (K : ℕ) : Raw.Idle.Address ↪ Seed.Sites K :=
  (Layout.left _ _).trans (Layout.left _ _)

abbrev Wide (i : ℕ) := Occurrence (firstScan i) (First i) (i + 1)
abbrev Tall (i : ℕ) := Occurrence (secondScan i) (Second i) (i + 1)

def wide (i : Fin K) : Wide i.val ↪ Seed.Sites K where
  toFun := Calendar.leftLeg i
  inj' := by
    rintro (a|⟨q, p⟩) (b|⟨v, u⟩) h
    · have e := Sigma.mk.inj (Sum.inr.inj (Sum.inl.inj h))
      exact congrArg Sum.inl (Sum.inl.inj (eq_of_heq e.2))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    have e := Prod.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (Prod.ext
      (Sum.inl.inj (eq_of_heq (Sigma.mk.inj e.1).2)) e.2)

def tall (i : Fin K) : Tall i.val ↪ Seed.Sites K where
  toFun := Calendar.rightLeg i
  inj' := by
    rintro (a|⟨q, p⟩) (b|⟨v, u⟩) h
    · have e := Sigma.mk.inj (Sum.inr.inj (Sum.inl.inj h))
      exact congrArg Sum.inl (Sum.inr.inj (eq_of_heq e.2))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    have e := Prod.mk.inj (Sum.inr.inj h)
    exact congrArg Sum.inr (Prod.ext
      (Sum.inr.inj (eq_of_heq (Sigma.mk.inj e.1).2)) e.2)

abbrev Stage (K : ℕ) := Option (Fin K × Bool)

def tag : Seed.Sites K → Stage K
  | .inl (.inl _) => none
  | .inl (.inr ⟨i, .inl _⟩) | .inr (⟨i, .inl _⟩, _) => some (i, false)
  | .inl (.inr ⟨i, .inr _⟩) | .inr (⟨i, .inr _⟩, _) => some (i, true)

noncomputable def part : Stage K → Part (Pin (Seed.Sites K))
  | none => ⟨_, pins (initial K), Encoder.edges⟩
  | some (i, false) => ⟨_, pins (wide i), Strip.edges (firstScan i) (i.val + 1)⟩
  | some (i, true) => ⟨_, pins (tall i), Strip.edges (secondScan i) (i.val + 1)⟩

theorem tag_eq (i : Stage K) (a : (part i).Port) : tag ((part i).atPort a).1 = i := by
  rcases i with _|⟨i, _|_⟩
  · rfl
  · change Pin (Wide i) at a
    rcases a with ⟨_|⟨_, _⟩, _⟩ <;> rfl
  change Pin (Tall i) at a
  rcases a with ⟨_|⟨_, _⟩, _⟩ <;> rfl

theorem disjoint (K : ℕ) : Part.separate (part (K := K)) := by
  intro i j a b h
  exact (tag_eq i a).symm.trans ((congrArg (fun p => tag p.1) h).trans (tag_eq j b))

noncomputable def base (K : ℕ) := Part.parallel part (disjoint K)

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
