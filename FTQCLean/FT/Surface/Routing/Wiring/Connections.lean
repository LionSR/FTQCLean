/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Recurse

/-!
# All root handoffs and the adaptive register

A current register input need not know this slot's factory result.
A previous slot's result is available precisely when the next
instruction requests its inputs. All roots retain their private
retry and storage work, whether or not their results are used.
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

namespace Chip

variable {b : ℕ} (fit : Fits n) (hk : 0 < k)

theorem attached_same (F G : Roots K r n k) (a z : Fin (8 * k) → Step (n + 1))
    (e : ∀ j, Parcel.Same b (F.make j) (G.make j))
    (h : ∀ j : Fin (8 * k), boundary K r j ≤ b → a j = z j) :
    Seen b (network F fit hk a).board (network G fit hk z).board := by
  have g : Pipeline.Prefix b (pipeline F fit hk a) (pipeline G fit hk z) := by
    refine ⟨rfl, fun _ => rfl, h, ?_⟩
    intro j l
    have p := (e j).result l
    exact Rack.same rfl p.1 p.2
  exact (Pool.seen F G fun j => (e j).seen).union g.seen

variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (ω : Ω) (v : Stock K r n k) (u : (roots path (fuse L) ω v).Tape)
    (ψ : Ω) (w : Stock K r n k) (s : (roots path (fuse L) ψ w).Tape)

def Histories (b : ℕ) := ∀ j : Fin (8 * k),
  Foundry.Recorded K (launch K j) b r
    (panel path (fuse L) ω v j) (leaves path (fuse L) ω v j) (u j)
    (panel path (fuse L) ψ w j) (leaves path (fuse L) ψ w j) (s j)

theorem factories (e : Histories path L ω v u ψ w s b) (j : Fin (8 * k)) :
    Parcel.Same b ((allRoots path L ω v u).make j) ((allRoots path L ψ w s).make j) :=
  (Foundry.stable (Plant.root K r n j) _ _ _ _ _ _ (e j)).retime (delivery_time K r j)

theorem wired_same (a z : Fin (8 * k) → Step (n + 1))
    (e : Histories path L ω v u ψ w s b)
    (h : ∀ j : Fin (8 * k), boundary K r j ≤ b → a j = z j) :
    Seen b (wired path L ω v u fit hk a).board (wired path L ψ w s fit hk z).board :=
  attached_same fit hk _ _ a z (factories path L ω v u ψ w s e) h

end Chip

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
