/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Terminal

/-!
# The merge parity register

One latch takes the XOR of the first noisy seam signs. Every call
also advances the parity book. The output is committed on the last
joint syndrome round, before bridge readout or Bell measurement.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise
open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

variable {m T : ℕ}


abbrev Sign (m T : ℕ) := F2 × State (seam m T)

noncomputable def latch (i : ℕ) (s : Sign m T) (w : Word (SurfaceMergeZCheck m)) :
    Sign m T :=
  (if i = 0 then bit (w ∘ Sum.inr) else s.1, (seam m T).push retained i s.2 w)

noncomputable def collect (o : Tape m T) : ℕ → Sign m T
  | 0 => (0, 0, emptyBook _ _ _)
  | i + 1 => latch i (collect o i) (sample o i)

def initialSign (o : Tape m T) (i : ℕ) := if i = 0 then 0 else bit (o 0 ∘ Sum.inr)

theorem collecting (o : Tape m T) (i : ℕ) :
    collect o i = (initialSign o i, (seam m T).stream retained o _ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [collect, ih, latch, Port.stream]
    cases i with
    | zero => simp [initialSign, sample]
    | succ i => simp [initialSign]

noncomputable def parity (s : Sign m T) : F2 := s.1 + close s.2.2 ()

theorem reported (o : Tape m T) :
    label o = parity (collect o (T + 1)) := by
  rw [parity_port, collecting]
  rfl

end SurfaceComputation.Frontier
