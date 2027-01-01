/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Script

/-!
# Composition of nonanticipating factory controllers

At the block boundary, equal past records force equal arguments
for the branch continuation. Unrelated private outcomes need
not match, even if their Kraus indices have different types.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Relay (Supplies)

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

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Bench

variable {m : ℕ} {A B : Type} {l r : List Timing.Slot}
    {M : Clock.Active m → Supplies m → Run 6 m A}
    {N : A → Clock.Active m → Supplies m → Run 6 m B}

namespace Script

theorem same (g : ∀ a, Script m r (N a)) {a b : A}
    (D : Clock.Active m) (p : Supplies m) (t : (N a D p).Tape)
    (E : Clock.Active m) (q : Supplies m) (u : (N b E q).Tape)
    (e : a = b) :
    Control.Before r.length ((g a).replay D p t) ((g b).replay E q u)
      ((N a D p).value t) ((N b E q).value u) := by
  subst b
  exact (g a).causal D p t E q u

noncomputable def bind (h : Script m l M) (g : ∀ a, Script m r (N a)) :
    Script m (l ++ r) (fun D p => (M D p).bind fun a => N a D p) where
  replay D p t := Control.join (h.replay D p t.1) ((g ((M D p).value t.1)).replay D p t.2)
  aligned D p t := by
    rw [List.length_append]
    exact (h.aligned D p t.1).join ((g ((M D p).value t.1)).aligned D p t.2)
  follows D p t := .bind (N := fun a => N a D p) t
    (h.follows D p t.1) ((g ((M D p).value t.1)).follows D p t.2)
  causal D p t E q u := by
    rw [List.length_append]
    exact (h.causal D p t.1 E q u.1).join
      (same g (a := (M D p).value t.1) (b := (M E q).value u.1) D p t.2 E q u.2)
      (h.aligned D p t.1) (h.aligned E q u.1)

noncomputable def seq {R : Clock.Active m → Supplies m → Run 6 m B}
    (h : Script m l M) (g : Script m r R) :
    Script m (l ++ r) (fun D p => (M D p).thenDo (R D p)) :=
  .bind (N := fun _ => R) h (fun _ => g)

end Script

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
