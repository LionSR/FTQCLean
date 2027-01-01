/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Contacts

/-!
# Patch interfaces at a common boundary

A completed source and a starting destination can be connected by
their logical coordinate names. Distinct times separate contacts
from different steps regardless of which alternative runs.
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

namespace PatchWire

open Calendar (Key)

variable {p w t : ℕ} {I J : Type}

structure Offer (K r n k p t : ℕ) where
  source : Fin p ↪ Product K r n k
  label : Fin p → Equiv.Perm (Q K)
  done : ∀ i, ready (source i) = t

structure Intake (K r n k p t : ℕ) where
  dest : Fin p ↪ Port K r n k × Bool
  mode : Fin p → Bool
  label : Fin p → Equiv.Perm (Q K)
  start : ∀ i, Epoch.begins (dest i).1 = t

def transfer (S : Offer K r n k p t) (D : Intake K r n k p t) :
    Contacts K r n k (Fin p) where
  fromPatch := S.source
  toPatch := D.dest
  surgery := D.mode
  rename i := (S.label i).trans (D.label i)
  delivered i := (S.done i).trans (D.start i).symm

theorem transfer_time (S : Offer K r n k p t) (D : Intake K r n k p t) (i : Fin p) :
    ready ((transfer S D).fromPatch i) = t := S.done i

def different {X : Type} (f : X → ℕ) (c : I ↪ ℕ)
    (g : I → Fin p ↪ X) (h : ∀ i j, f (g i j) = c i) : I × Fin p ↪ X where
  toFun x := g x.1 x.2
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    have eq := c.injective ((h i a).symm.trans ((congrArg f e).trans (h j b)))
    subst j
    exact Prod.ext rfl ((g i).injective e)

/-- Handoffs at different boundaries cannot consume the same output. -/
noncomputable def series (c : I ↪ ℕ) (S : ∀ i : I, Offer K r n k p (c i))
    (D : ∀ i : I, Intake K r n k p (c i)) : Contacts K r n k (I × Fin p) where
  fromPatch := different ready c (fun i => (S i).source) (fun i => (S i).done)
  toPatch := different (fun x : Port K r n k × Bool => Epoch.begins x.1)
    c (fun i => (D i).dest) (fun i => (D i).start)
  surgery x := (D x.1).mode x.2
  rename x := ((S x.1).label x.2).trans ((D x.1).label x.2)
  delivered x := (transfer (S x.1) (D x.1)).delivered x.2

/-- A sequence of protected pair operations with no intervening idle layer. -/
def cut (K t w : ℕ) : Fin w ↪ ℕ where
  toFun i := t + i.val * span (K + 1)
  inj' := fun _ _ e => Fin.ext (Nat.eq_of_mul_eq_mul_right (nonempty _)
    (Nat.add_left_cancel e))

theorem advance (K t : ℕ) (i : Fin w) :
    cut K t (w + 1) i.succ = cut K t w i + span (K + 1) := by
  change t + (i.val + 1) * span (K + 1) = t + i.val * span (K + 1) + span (K + 1)
  rw [Nat.succ_mul, add_assoc]

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
