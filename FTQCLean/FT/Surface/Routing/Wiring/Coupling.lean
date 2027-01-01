/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.TerminalEnds

/-!
# Connecting two ends of a local computation

A contact can only use terminal pins of the previous matching
and initial pins of the next one. The clock also certifies
availability at the two ends of a complete execution window.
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

namespace Matching

variable {A B I : Type} {F G : Matching A} {t : A → ℕ}

theorem timed.first (h : F.timed t) {a : A} (z : t a = 0) : F.source a := by
  intro b e
  have := h e
  omega

theorem timed.last (h : F.timed t) {a : A} (b : ∀ x, t x < t a + 1) : F.sink a := by
  intro c e
  exact (b c).ne (h e)

theorem pair_in {p q : I ↪ A} {x : A} (d : ∀ i, q i ≠ x) : (pair p q).source x := by
  rintro _ ⟨i, _, e⟩
  exact d i e

theorem pair_out {p q : I ↪ A} {x : A} (d : ∀ i, p i ≠ x) : (pair p q).sink x := by
  rintro _ ⟨i, e, _⟩
  exact d i e

def empty (A : Type) : Matching A where
  edge _ _ := False
  forward h := False.elim h
  backward h := False.elim h

theorem empty_time (t : A → ℕ) : (empty A).timed t := fun _ _ h => h.elim

def toFlow (F : Matching (Leg K r n k)) (h : F.timed instant)
    (extra : Leg K r n k → Prop) : Flow K r n k where
  used a := extra a ∨ ¬ F.source a ∨ ¬ F.sink a
  link := F.edge
  connected := fun e => ⟨Or.inr (Or.inr fun u => u _ e), Or.inr (Or.inl fun u => u _ e)⟩
  next := fun e => h e
  forward := F.forward
  backward := F.backward

theorem wire {F : Matching (Leg K r n k)} (h : F.timed instant)
    (extra : Leg K r n k → Prop) {a b : Leg K r n k} (e : F.edge a b) :
    (F.toFlow h extra).wire b = (F.toFlow h extra).wire a :=
  (F.toFlow h extra).handoff e

end Matching

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
