/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Alphabet

/-!
# An independent label at each physical occurrence

The Bernoulli fault rate and the distribution of fresh labels are
common to all occurrences. Converting a label to a joint Pauli may
depend on the location. In particular, one-wire idles, two-wire
gates and measurements can have different conditional errors.
Only the indicated seam readouts must use a common conversion.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed

open Marked.Disintegration (sample)

abbrev Tape (A : Type) (m T : ℕ) := Location m T → Option A

structure Source (A : Type) [Fintype A] where
  p : ℝ
  pos : 0 < p
  bound : p < 1
  labels : A → ℝ
  valid : IsProbDist labels
  markAt : {m T : ℕ} → Location m T → A → Stamp
  readout : A → Stamp
  common : ∀ {m T : ℕ} (j : Fin (m + 1)) (i : Fin (T + 1)), markAt (sensor j T i) = readout
  visible : ∃ u : A, (readout u).1.1 = 1 ∧ 0 < labels u

namespace Source

variable {A : Type} [Fintype A] (M : Source A)

def record (z : Tape A m T) : Pattern m T := fun l => (z l).map (M.markAt l)

def sensed (x : Option A) := reports (x.map M.readout)

instance : DecidablePred M.sensed := fun x =>
  inferInstanceAs (Decidable (reports (x.map M.readout)))

def options (f : Location m T → Option A × Option A) : Pairing m T :=
  fun l => ((f l).1.map (M.markAt l), (f l).2.map (M.markAt l))

variable (f : Location m T → Option A × Option A)

theorem select (S : Support m T) :
    M.record (sample f S) = sample (M.options f) S := by
  funext l
  by_cases h : l ∈ S <;> simp [record, options, sample, Marked.Disintegration.pick, h]

theorem admitted (h : ∀ l, ¬M.sensed (f l).1 ∧ M.sensed (f l).2) : Admits (M.options f) := by
  intro j i
  simp only [options, M.common]
  exact h _

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
