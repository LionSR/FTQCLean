/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Depolarizing
import FTQCLean.FT.Surface.Trellis.MergeRecord.StampLaw

/-!
# Gate-dependent depolarizing rates

The same independent label law induces the uniform nonidentity
Pauli on either one or two wires. Only the edges actually used
by CNOT receive two-wire Paulis. State preparation and readout
receive an X with conditional probability one.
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

noncomputable def weights : Kind → Stamp → ℝ
  | .singleWire, s => if s.2 = 0 ∧ s.1 ≠ 0 then 1 / 3 else 0
  | .joint, s => if s = 0 then 0 else 1 / 15
  | .initialize, s => if s = xStamp then 1 else 0
  | .measure, s => if s = xStamp then 1 else 0

theorem conditional_law (k : Kind) (x : Stamp) :
    (∑ s with act k s = x, uniform s) = weights k x := by
  cases k with
  | singleWire =>
    rcases x with ⟨a, b⟩
    by_cases h : b = 0
    · subst b
      simp [act, single_error, weights, ite_not]
    simp [act, weights, Ne.symm h, h]
  | joint =>
    change (∑ s with s = x, uniform s) = uniform x
    rw [sum_filter, sum_ite_eq', ite_eq_left (mem_univ x)]
  | «initialize» | measure =>
    by_cases h : x = xStamp
    · subst x
      simp [act, weights, valid.sum_eq_one]
    simp [act, weights, h, Ne.symm h]

variable {p : ℝ} (hp : 0 < p) (hu : p < 1)

theorem conditional (l : Location m T) :
    (noise hp hu).conditional l = weights (kind l) :=
  funext (conditional_law (kind l))

theorem law (b : F2) (o : Reports m T) :
    (noise hp hu).raw b o =
    ∑ x : Pattern m T, (∏ l, Marked.single p (weights (kind l)) (x l)) *
      born (physical x) b o := by
  rw [Source.physical_law]
  simp only [Source.probabilityOf, conditional]
  rfl

end Circuit
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
