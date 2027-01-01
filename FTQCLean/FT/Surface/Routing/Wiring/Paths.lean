/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Complete

/-!
# Paths through repeated extraction and teleportation

Transport a native path into the global matching without skipping
any clock instants. Only the data operands of surgery continue to
a Bell circuit. Its bridge is prepared and read in place.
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

open PatchWire (Network)
open Memory.Extraction (Round pairRound)

variable (C : Flow K r n k)

theorem track_path {d : ℕ} (p : Fin (d + 1) → Leg K r n k)
    (h : ∀ i : Fin d, C.link (p i.castSucc) (p i.succ)) :
    C.Chain (p 0) (p (Fin.last d)) := by
  suffices ∀ i, C.Chain (p 0) (p i) from this _
  intro i
  induction i using Fin.induction with
  | zero => exact .refl
  | succ i ih => exact .tail ih (h i)

namespace Extraction

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

theorem data_path (T : ℕ) (q : P) (f : Pin (R.Events T) → Leg K r n k)
    (h : ∀ ⦃a b⦄, (scanEdges R T).edge a b → C.link (f a) (f b)) :
    C.Chain (f (PatchWire.enter R T q, false)) (f (.inr q, false)) := by
  rw [← at_start, ← at_end]
  apply track_path (d := (T + 1) * 21) C (fun i => f (data R T q i))
  intro i
  exact h (Part.link (pieces R T) (separate R T) (i := .inl q)
    (a := i.castSucc) (b := i.succ) (chain.step i))

end Extraction

namespace Global

variable (G : Network K r n k) (u : PatchWire.Port K r n k)

theorem row_link {a b : Pin (Local K)} (h : (Row.edges K (mode G u)).edge a b) :
    (flow G).link (rowPin u a) (rowPin u b) :=
  local_link G (Part.link _ (separate (mode G)) (i := .inl u) (a := a) (b := b) h)

theorem memory {a b : Pin ((pairRound (K + 1)).Events (K + 1))}
    (h : (Extraction.scanEdges (pairRound (K + 1)) (K + 1)).edge a b) :
    (flow G).link (rowPin u (left a)) (rowPin u (left b)) :=
  row_link G u (Or.inl (left_link _ h))

theorem merge {a b : Pin ((Merged.checks (K + 1)).Events (K + 1))}
    (h : (Extraction.scanEdges (Merged.checks (K + 1)) (K + 1)).edge a b) :
    (flow G).link (rowPin u (right (left a))) (rowPin u (right (left b))) :=
  row_link G u (Or.inl (right_link _ (left_link _ h)))

theorem bell {a b : Pin (Patches (K + 1) × Bell.Pulse)}
    (h : (Terminal.edges (Patches (K + 1))).edge a b) :
    (flow G).link (rowPin u (right (right a))) (rowPin u (right (right b))) :=
  row_link G u (Or.inl (right_link _ (right_link _ h)))

theorem data_path (q : Patches (K + 1)) :
    (flow G).Chain (rowPin u (PatchWire.newInput (mode G u) q, false))
      (rowPin u (Row.leave K (mode G u) q)) := by
  cases mode G u
  · exact Extraction.data_path (flow G) (pairRound (K + 1)) _ q
      (fun a => rowPin u (left a)) (fun _ _ => memory G u)
  exact Extraction.data_path (flow G) (Merged.checks (K + 1)) _ (.inl q)
    (fun a => rowPin u (right (left a))) (fun _ _ => merge G u)

theorem bell_path (q : Patches (K + 1)) (w : Terminal.Role) :
    let p := fun i => rowPin u (right (right (Terminal.onWire q w i)))
    (flow G).Chain (p 0) (p (Fin.last (Terminal.length w))) := by
  intro p
  exact track_path (flow G) p (fun i => bell G u (Terminal.route q w i))

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
