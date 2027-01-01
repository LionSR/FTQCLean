/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Mapping
import FTQCLean.FT.Surface.Syndrome.Factory.Execution

/-!
# One location type for the complete reserved execution

Use a single slot for each original seam operation, destructive read and
raw encoder occurrence. Use the actual gates and waits in repeated
extraction for every device, both growth stages and all standby regions.
Inactive alternatives are reserved in advance of the controller.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

namespace LayoutTable

def instruction (m : ℕ) : Reservation (Layout.Instruction m) :=
  (Reservation.direct _).beside
    ((Reservation.series (pairRound m) m).beside (Reservation.direct _))

def growth (i : ℕ) : Reservation (Layout.Increase i) :=
  (Reservation.series (rectRound (i + 2) (i + 1)) (i + 1)).beside
    (Reservation.series (rectRound (i + 2) (i + 2)) (i + 1))

def leaf (K : ℕ) : Reservation (Layout.SourceAddr 24 K) :=
  (Reservation.direct _).beside (Reservation.family (Y := fun i : Fin K => Layout.Increase i.val)
    (fun i => growth i.val))

def tree (K : ℕ) : (r : ℕ) → Reservation (Layout.Tree 24 K r)
  | 0 => leaf K
  | r + 1 => (((instruction (K + 1)).copies Addr).beside ((tree K r).copies QRM15Point)).copies
      Retry

end LayoutTable

def table (K r n k : ℕ) : Reservation (Locations K r n k) :=
  ((LayoutTable.instruction (K + 1)).copies (Fin (steps n (Timing.ticks K r) k))).beside
    ((LayoutTable.tree K r).copies (Fin (8 * k)))

abbrev Location (K r n k : ℕ) := (table K r n k).Event

structure FaultLabels (Ω : Type) (K r n k : ℕ) where
  pauli : Ω → Location K r n k → Stamp
  merge : Ω → Locations K r n k → Faults (K + 1) (K + 1)

variable {K r n k : ℕ} {Ω Y : Type}

noncomputable def FaultLabels.expand (L : FaultLabels Ω K r n k) :
    Labels Ω (Locations K r n k) (K + 1) where
  pauli ω := (table K r n k).expand (L.pauli ω)
  merge := L.merge

variable [DecidableEq (Locations K r n k)] (path : Ω → Finset (Location K r n k))
  (L : FaultLabels Ω K r n k)

noncomputable def draw (ω : Ω) :=
  L.expand.seed ((table K r n k).path path) ω

theorem at_location [DecidableEq (Location K r n k)] (ω : Ω) (e : Location K r n k) :
    let x := (table K r n k).place e
    (draw path L ω).stamp x.1 x.2 = if e ∈ path ω then L.pauli ω e else 0 :=
  (table K r n k).occurs path L.pauli ω e

noncomputable def output [Fintype Ω] [DecidableEq Y] (hn : 0 < n)
    (P : Logical.Circuit n Y k) (μ : Ω → ℝ) (ψ : Logical.State n) (y : Y) :=
  ∑ ω, μ ω * evaluate (draw path L ω) hn P (encode (K + 1) ψ) y

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Syndrome
