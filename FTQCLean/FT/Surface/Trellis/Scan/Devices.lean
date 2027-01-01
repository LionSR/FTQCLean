/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Sign
import FTQCLean.FT.Surface.Live.Bell.Merge

/-!
# Controller states at the memory and surgery terminals

The two finite books suffice for every possible terminal sheet.
The additional merge parity register is complete before the
bridge is read. Feed-forward of the bridge sign is separate.
-/

open Finset Matrix ZFrame SurfaceComputation

namespace LatticeSurgery.Seam.Parallel

open Time Time.Detector
open Bell (Sheet MemTape MergeTape SplitTape sz sx)

namespace DecoderPort

open Frontier (memX memZ inherited)

variable {m T : ℕ}

abbrev Hold (m T : ℕ) := Frontier.State (memX m T) × Frontier.State (memZ m T)

noncomputable def memory (o : Memory.Reports m T) : Hold m T :=
  ((memX m T).ready id (fun i => (o i).1), (memZ m T).ready id (fun i => (o i).2))

noncomputable def applyHold (s : Hold m T) (r : Sheet m) : Sheet m :=
  ((memX m T).finish id s.1 (sz r), (memZ m T).finish id s.2 (sx r))

theorem mem (o : Memory.Reports m T) : Bell.memDecode o = applyHold (memory o) := by
  funext r
  rw [Bell.memDecode, Memory.Extraction.MemoryDraw.correctX,
    Memory.Extraction.MemoryDraw.correctZ, Frontier.memX_port, Frontier.memZ_port]
  unfold applyHold memory
  rw [← Frontier.Port.last, ← Frontier.Port.last]
  rfl

abbrev Joint (m T : ℕ) :=
  Frontier.State (inherited m T) × Frontier.State (Frontier.split m T) × Frontier.Sign m T

noncomputable def merge (o : Reports m T) : Joint m T :=
  ((inherited m T).ready id (fun i => (o i).1 ∘ Sum.inl),
    (Frontier.split m T).ready id (fun i => (o i).2),
    Frontier.collect (T := T) (fun i => (o i).1) (T + 1))

noncomputable def applyJoint (s : Joint m T) (r : Sheet m) : Sheet m :=
  ((inherited m T).finish id s.1 (sz r),
    splitResidual ((Frontier.split m T).finish id s.2.1 (sx r)))

theorem joint (o : SplitTape m T) : Bell.mergeDecode o = applyJoint (merge o.1) := by
  funext r
  rw [Bell.mergeDecode, Frontier.inherited_port, Frontier.split_port]
  unfold applyJoint merge
  rw [← Frontier.Port.last, ← Frontier.Port.last]
  rfl

theorem bit (r : MergeTape m T) :
    Bell.parity r = Frontier.parity (merge r.1.1).2.2 :=
  Frontier.reported _

end DecoderPort

end LatticeSurgery.Seam.Parallel
