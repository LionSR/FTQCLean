/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Extension

/-!
# A pipeline using a reserved family of lines and deliveries

A last feedback or consumed packet is released once. This
argument includes the case where a packet is installed on the
last step and goes directly to the next region.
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

variable {p w t : ℕ}

variable {d : ℕ} {G : Network K r n k} {R : Region K r n k}

theorem Rack.accepted (D : Rack K r n k w t) (h : ∀ j, Sum.inl (D.port j) ∈ R)
    (c : Accepts G R D.packet) (size : p = (w + 1) * 2) (a : Step p) (i : Fin p) :
    Accepts G R (D.deliver size a i) := by
  rw [Rack.deliver]
  split
  · exact Or.inl (h (line w a ((plan size a).symm i).1))
  rename_i b _
  cases b
  · exact Or.inl (h 0)
  · exact Or.inl (h 0)
  · exact Or.inl (h 0)
  exact c

namespace Pipeline

variable {F : Pipeline K r n k p w t d}

structure FitsIn (F : Pipeline K r n k p w t d) (G : Network K r n k)
    (R : Region K r n k) : Prop where
  fresh : Disjoint G.region R
  input : ∀ i, Accepts G R (F.input.source i)
  wires : ∀ j i, Sum.inl ((F.rack j).port i) ∈ R
  supplies : ∀ j, Accepts G R (F.rack j).packet

theorem sent (h : F.FitsIn G R) (j : Fin d) (i : Fin p) :
    Accepts G R ((F.after j).source i) :=
  (F.rack j).accepted (h.wires j) (h.supplies j) F.size (F.step j) i

theorem single_mode (F : Pipeline K r n k p w t d) (x y : Fin d × Fin p)
    (e : (F.route.toPatch x).1 = (F.route.toPatch y).1) :
    F.route.surgery x = F.route.surgery y := by
  rcases x with ⟨j, i⟩
  rcases y with ⟨l, a⟩
  have g : j = l := (cut K t d).injective (((F.accept j).start i).symm.trans
    ((congrArg Epoch.begins e).trans ((F.accept l).start a)))
  subst l
  have b := (line w (F.step j)).injective ((F.rack j).port.injective e)
  exact congrArg (surgery (F.step j)) b

theorem fits (h : F.FitsIn G R) : Extension G R F.route where
  fresh := h.fresh
  send := by
    rintro ⟨j, i⟩
    by_cases e : j.val = 0
    · rw [F.first j e]
      exact h.input i
    let u : Fin d := ⟨j.val - 1, by omega⟩
    rw [F.next (j := u) (by dsimp [u]; omega)]
    exact sent h _ _
  uniform := F.single_mode
  into := by
    rintro ⟨j, i⟩
    exact h.wires j (line w (F.step j) ((plan F.size (F.step j)).symm i).1)

theorem outgoing_free (h : F.FitsIn G R) (hd : 0 < d) (i : Fin p) :
    (fits h).join.free ((F.final hd).source i) := by
  refine (fits h).release (sent h ⟨d - 1, by omega⟩ i) ?_
  rintro ⟨j, u⟩
  rw [(F.final hd).done i]
  have ht : ready (F.route.fromPatch (j, u)) = cut K t d j := (F.before j).done u
  rw [ht]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right j.isLt (nonempty _)) _

end Pipeline

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
