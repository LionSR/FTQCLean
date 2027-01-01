/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Chip

/-!
# A recursive factory in the global occurrence table

The descendants keep their global physical addresses and launch
time. Each subfactory has exactly its original preparation and
line deadlines.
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

open Relay.Tree (slot child)

variable {d t : ℕ}

abbrev Node (d : ℕ) := Relay.Tree.Ports d ⊕ Relay.Tree.Seeds d

structure Plant (K r n k t d : ℕ) where
  port : Relay.Tree.Ports d ↪ Port K r n k
  seed : Relay.Tree.Seeds d ↪ Seeds r k
  schedule : ∀ i, Epoch.begins (port i) = t + Calendar.within K d i
  supply : ∀ i x, Epoch.due (.inl (port i, x)) = t + Calendar.factory K d i x
  leaves : ∀ i, ready (K := K) (n := n) (.inr (.inr (seed i))) = t + duration K 0

namespace Plant

def root (K r n : ℕ) (j : Fin (8 * k)) : Plant K r n k (launch K j) r where
  port := (Layout.fix j).trans (Layout.right _ _)
  seed := Layout.fix j
  schedule i := Epoch.branch K r n j i
  supply i x := Epoch.tree K r n j i x
  leaves _ := rfl

def name (P : Plant K r n k t d) : Node d ↪ BankName K r n k := P.port.sumMap P.seed

def region (P : Plant K r n k t d) := Set.range P.name

theorem root_inside (K r n : ℕ) (j : Fin (8 * k)) :
    (root K r n j).region ⊆ Chip.factory K r n j := by
  rintro _ ⟨(a|s), rfl⟩ <;> rfl

variable (P : Plant K r n k t (d + 1))

def sub (c : Retry) (u : QRM15Point) : Plant K r n k t d where
  port := (Relay.Tree.branch d c u).trans P.port
  seed := (child d c u).trans P.seed
  schedule a := P.schedule (Relay.Tree.branch d c u a)
  supply a x := P.supply (Relay.Tree.branch d c u a) x
  leaves s := P.leaves (child d c u s)

def line (c : Retry) (a : Addr) := P.port (slot d c a)

theorem begins (c : Retry) (a : Addr) :
    Epoch.begins (P.line c a) = t + duration K d + Calendar.positionAt K a :=
  (P.schedule (slot d c a)).trans (Nat.add_assoc ..).symm

theorem preparation (c : Retry) (a : Addr) (x : Aim) :
    Epoch.due (.inl (P.line c a, x)) = t + Calendar.factory K (d + 1) (slot d c a) x :=
  P.supply (slot d c a) x

theorem line_injective (c : Retry) : Function.Injective (P.line c) :=
  P.port.injective.comp (slot d c).injective

end Plant

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
