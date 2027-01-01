/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Witness

/-!
# An arbitrary common physical noise source for this experiment

Reserve the original preparation circuit and one destructive
measurement of every data qubit. No independence between
the occurrences or Pauli types is imposed here. The source
is sampled before the quantum outcomes.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

structure Source (Ω : Type) (m : ℕ) where
  path : Ω → Finset (Joint.Scene m)
  mark : Ω → Row.Site m → Stamp
  flips : Ω → PatchWord m
  fit : ∀ ω, F2.support (flips ω) ⊆ (path ω).toRight

variable {Ω : Type} {m b : ℕ} {p : ℝ} (s : Source Ω m)

noncomputable def pulse (ω : Ω) :=
  (square m).draw (fun z => (s.path z).toLeft) s.mark ω

noncomputable def proxy (b : ℕ) (ω : Ω) := (square m).substitute false b (pulse s ω)

noncomputable def raw (b : ℕ) (ω : Ω) (a : F2) :=
  ∑ r, Read.measure (s.flips ω) ((square m).vector false b (pulse s ω) r) a

theorem normalized (b : ℕ) (ω : Ω) : IsProbDist (raw s b ω) := by
  constructor
  · exact fun _ => sum_nonneg fun _ _ => Read.nonneg _ _ _
  unfold raw
  rw [sum_comm]
  simp_rw [Read.total, Patch.vector_weight]
  exact Patch.total _ false _

def Overflow (b : ℕ) (ω : Ω) := (square m).overflow false b (pulse s ω)

def Fails (b : ℕ) (ω : Ω) := Readout.Fails ((proxy s b ω).1 + s.flips ω)

theorem good (ω : Ω) (ok : ¬ (Overflow s b ω ∨ Fails s b ω)) : raw s b ω 1 = 0 :=
  sum_eq_zero fun r _ => Joint.decoded (s.flips ω) (proxy s b ω) _
    ((square m).vector_pure false b (pulse s ω) (not_or.mp ok).1 r) (not_or.mp ok).2

theorem read_bound (b : ℕ) (hp : 0 ≤ p) (h : p ≤ Joint.threshold) :
    Witnessed s.path (fun _ => p) univ (Fails s b) (Read.risk m Row.rate) := by
  have u : Row.rate ≤ 1 := (Row.small Row.rate_pos.le le_rfl).1.trans (by norm_num)
  have a := Row.rate_pos.le
  refine Joint.read_charge s.path _ hp ?_
  refine Joint.paired s.path (proxy s b) s.flips s.fit hp a u h ?_
  exact (square m).proxy_paid false b _ s.mark (fun _ => hp) (fun _ => h)
    (sq_nonneg _) ((Charges.side_le a u).trans u)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
