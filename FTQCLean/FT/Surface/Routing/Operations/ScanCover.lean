/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.PinCover

/-!
# Accounting for every scan occurrence

Every native gate and idle has a live first operand. The
control and target of each physical two-qubit check both
appear at the same address and clock position.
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

namespace Extraction

open Memory.Extraction (Scan Pulse Round Beat Moment first last single zBeat xBeat
  pulses beats beats_perm beat_count clock clock_length clock_perm)

variable {T : ℕ}

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

open Memory.Extraction (Color link)

theorem cover (e : R.Events T) : (scanEdges R T).live (e, false) := by
  rcases e with ⟨⟨r, ⟨⟩|a|a⟩, p⟩|q
  · exact continuous R (.inl (r, single)) p
  · have h := z_live R r a (R.sz.locate a p)
    rw [occupied R.sz false a p] at h
    exact h
  · have h := x_live R r a (R.sx.locate a p)
    rw [occupied R.sx true a p] at h
    exact h
  exact continuous R (.inr ()) q

theorem joint_z (r : Fin (T + 1)) (t : Color) (u : {b : R.sz.Edge // b ∈ R.sz.gates t}) :
    let e : R.Events T := .inl ⟨(r, zBeat (link t)), Sum.inl u⟩
    ∀ b, (scanEdges R T).live (e, b) := by
  intro e b
  cases b
  · exact cover R e
  have g := z_live R r (link t) (.inr u.val.val.2)
  rw [(joint R.sz false t u).2] at g
  exact g

theorem joint_x (r : Fin (T + 1)) (t : Color) (u : {b : R.sx.Edge // b ∈ R.sx.gates t}) :
    let e : R.Events T := .inl ⟨(r, xBeat (link t)), Sum.inl u⟩
    ∀ b, (scanEdges R T).live (e, b) := by
  intro e b
  cases b
  · exact cover R e
  have g := x_live R r (link t) (.inr u.val.val.2)
  rw [(joint R.sx true t u).2] at g
  exact g

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
