/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Past

/-!
# Causal wiring at instruction boundaries

A current input uses the current instruction and the previous
output. Its destination and mode are independent of the packet
that might become available only at the end of this instruction.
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

variable {b p w t d : ℕ} {I : Type}

namespace Pipeline

variable {F G : Pipeline K r n k p w t d}

structure Prefix (b : ℕ) (F G : Pipeline K r n k p w t d) : Prop where
  fixed : F.input = G.input
  port : ∀ j, (F.rack j).port = (G.rack j).port
  instruction : ∀ j, cut K t d j ≤ b → F.step j = G.step j
  packet : ∀ j, cut K t d j + span (K + 1) ≤ b → F.rack j = G.rack j

namespace Prefix

variable (h : Prefix b F G)

include h

theorem output (j : Fin d) (e : cut K t d j + span (K + 1) ≤ b) :
    F.after j = G.after j := by
  rw [after, after, h.packet j e, h.instruction j ((Nat.le_add_right _ _).trans e)]

theorem previous (j : Fin d) (e : cut K t d j ≤ b) : F.before j = G.before j := by
  rcases j with ⟨_|i, hi⟩
  · rw [before, before, h.fixed]
  let a : Fin d := ⟨i, by omega⟩
  have l : cut K t d a + span (K + 1) ≤ b := by
    change t + i * span (K + 1) + span (K + 1) ≤ b
    change t + (i + 1) * span (K + 1) ≤ b at e
    rwa [Nat.succ_mul, ← add_assoc] at e
  rw [before, before, h.output a l]

theorem accepts (j : Fin d) (e : cut K t d j ≤ b) : F.accept j = G.accept j := by
  rw [accept, accept, h.instruction j e]
  exact Rack.same_inputs (h.port j) _ _

theorem seen : Seen b F.route.board G.route.board := by
  refine Seen.contacts _ _ (fun x => cut K t d x.1)
    (fun x => (F.accept x.1).start x.2) (fun x => (G.accept x.1).start x.2) ?_
  rintro ⟨j, i⟩ e
  change cut K t d j ≤ b at e
  change (transfer (F.before j) (F.accept j)).contact i =
    (transfer (G.before j) (G.accept j)).contact i
  rw [h.previous j e, h.accepts j e]

theorem finished (hd : 0 < d) (e : t + d * span (K + 1) ≤ b) :
    F.final hd = G.final hd := by
  let j : Fin d := ⟨d - 1, by omega⟩
  have u : cut K t d j + span (K + 1) ≤ b := by
    change t + (d - 1) * span (K + 1) + span (K + 1) ≤ b
    rwa [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  rw [final, final, h.output j u]

end Prefix

end Pipeline

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
