/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Stages

/-!
# Parallel internal wires on the growth calendar

A raw encoder starts at layer zero. At every size the two
rectangles occupy successive intervals of the seed ledger.
Their opening times distinguish all the handoffs uniquely.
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

open Calendar (growStart growth_chain)

noncomputable def tick (x : Pin (Seed.Sites K)) := Calendar.seedTime x.1

theorem wide_time (i : Fin K) (a : Pin (Wide i.val)) :
    tick (pins (wide i) a) =
      growStart i false + Strip.tick (firstScan i) (i.val + 1) a := by
  rcases a with ⟨_|⟨_, _⟩, _⟩ <;> rfl

theorem tall_time (i : Fin K) (a : Pin (Tall i.val)) :
    tick (pins (tall i) a) =
      growStart i true + Strip.tick (secondScan i) (i.val + 1) a := by
  rcases a with ⟨_|⟨_, _⟩, _⟩ <;> rfl

theorem base_time (K : ℕ) : (base K).timed tick := by
  apply Part.timed
  rintro (_|⟨i, _|_⟩)
  · exact Encoder.timed
  · exact (Strip.timed (firstScan i) (i.val + 1)).shift (growStart i false) (wide_time i)
  exact (Strip.timed (secondScan i) (i.val + 1)).shift (growStart i true) (tall_time i)

theorem middle (i : ℕ) : growStart i false < growStart i true := by
  rw [← (growth_chain i).1]
  exact Nat.lt_add_of_pos_right (nonempty _)

theorem later {i j : ℕ} (h : i < j) (p q : Bool) : growStart i p < growStart j q := by
  have h₁ : growStart i p ≤ growStart i true := by
    cases p
    · exact (middle _).le
    exact le_rfl
  have h₂ : growTime (i + 1) ≤ growTime j := grow_mono h
  have h₃ := (growth_chain i).2
  have h₄ := nonempty (i + 1)
  have h₅ : 6 + growTime j ≤ growStart j q := Nat.le_add_right _ _
  omega

def begins (x : Fin K × Bool) := growStart x.1 x.2

theorem unique : Function.Injective (begins (K := K)) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  change growStart i p = growStart j q at h
  rcases lt_trichotomy i.val j.val with e|e|e
  · exact ((later e p q).ne h).elim
  · obtain rfl := Fin.ext e
    cases p <;> cases q
    · rfl
    · exact ((middle _).ne h).elim
    · exact ((middle _).ne h.symm).elim
    rfl
  exact ((later e q p).ne h.symm).elim

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
