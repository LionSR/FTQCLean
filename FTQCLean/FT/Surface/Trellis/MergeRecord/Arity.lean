/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Media

/-!
# Single-port, paired, preparation and readout occurrences

Branch on the event type of the actual reservation. An occupied
edge takes one joint label. A free site in the same layer takes
a one-wire label. Ancillas use the computational basis for birth
and death in both scans. The X scan changes basis on the data.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Circuit

inductive Kind
  | singleWire
  | joint
  | initialize
  | measure

def scan {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]
    (S : Scan P C) : (a : Pulse) → S.Occurrence a → Kind
  | .inl _, e => Sum.elim (fun _ => .initialize) (fun _ => .singleWire) e
  | .inr (.inl _), e => Sum.elim (fun _ => .joint) (fun _ => .singleWire) e
  | .inr (.inr _), e => Sum.elim (fun _ => .measure) (fun _ => .singleWire) e

def layer (m : ℕ) : (b : Beat) → (checks m).Live b → Kind
  | .inl _, _ => .singleWire
  | .inr (.inl a), e => scan (checks m).sz a e
  | .inr (.inr a), e => scan (checks m).sx a e

def kind : Location m T → Kind
  | .inl ⟨(_, b), e⟩ => layer m b e
  | .inr _ => .singleWire

theorem seam_read (j : Fin (m + 1)) (i : Fin (T + 1)) :
    kind (sensor j T i) = .measure := rfl

def compress (s : Stamp) : F2 × F2 := if s.1 = 0 then s.2 else s.1

def act : Kind → Stamp → Stamp
  | .singleWire, s => (compress s, 0)
  | .joint, s => s
  | .initialize, _ => xStamp
  | .measure, _ => xStamp

end Circuit
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
