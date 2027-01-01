/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Arity
import FTQCLean.FT.Surface.Trellis.MergeRecord.Distribution
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Decision

/-!
# A circuit-level law with independent faults at rate p

On a fault, take a uniform nonidentity two-port Pauli. For a
single output the first nonidentity component is uniform on the
three nonidentity Paulis. A preparation or measurement fault
flips the computational bit. This choice gives q = p exactly.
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

noncomputable def uniform (s : Stamp) : ℝ := if s = 0 then 0 else 1 / 15

theorem valid : IsProbDist uniform := by
  constructor
  · intro s
    unfold uniform
    split <;> norm_num
  simp only [Fintype.sum_prod_type, F2.sum_eq]
  norm_num [uniform, Prod.ext_iff]

theorem single_error (x : F2 × F2) :
    (∑ s with compress s = x, uniform s) = if x = 0 then 0 else 1 / 3 := by
  rcases x with ⟨x, y⟩
  rw [sum_filter]
  simp only [Fintype.sum_prod_type, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one x with rfl|rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl|rfl <;>
    norm_num [uniform, compress, Prod.ext_iff]

variable {p : ℝ} (hp : 0 < p) (hu : p < 1)

noncomputable def noise : Source Stamp where
  p := p
  pos := hp
  bound := hu
  labels := uniform
  valid := valid
  markAt l := act (kind l)
  readout _ := xStamp
  common _ _ := rfl
  visible := ⟨xStamp, rfl, by norm_num [uniform, xStamp, Prod.ext_iff]⟩

theorem effective : (noise hp hu).rate = p := by
  have e : (noise hp hu).frequency = 1 := by
    change (∑ x : Stamp with xStamp.1.1 = 1, uniform x) = 1
    simpa [xStamp] using valid.sum_eq_one
  rw [Source.rate, e, mul_one]
  rfl

end Circuit
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
