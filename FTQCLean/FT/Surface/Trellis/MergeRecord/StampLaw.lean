/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Distribution

/-!
# Eliminating latent labels on the entire physical ledger

Push the tape through its location-dependent stamp map and
compute every atom of the resulting product law. This also
relates the response to a direct sum over physical marks.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A)

noncomputable def conditional (l : Location m T) (x : Stamp) :=
  ∑ a with M.markAt l a = x, M.labels a

theorem atom (l : Location m T) (x : Symbol) :
    (∑ a with Option.map (M.markAt l) a = x, M.one a) =
      Marked.single M.p (M.conditional l) x := by
  rw [sum_filter, Fintype.sum_option]
  cases x <;> simp [one, Marked.single, conditional, sum_filter, mul_sum]

noncomputable def probabilityOf (x : Pattern m T) :=
  ∏ l, Marked.single M.p (M.conditional l) (x l)

noncomputable def localMass (x : Pattern m T) (l : Location m T) (a : Option A) :=
  if a.map (M.markAt l) = x l then M.one a else 0

open scoped Classical in
theorem product (x : Pattern m T) :
    (∑ z with M.record z = x, M.weight z) = M.probabilityOf x := by
  have cell (z : Tape A m T) :
      @ite ℝ (M.record z = x) (Classical.propDecidable _) (M.weight z) 0 =
      ∏ l, M.localMass x l (z l) := by
    by_cases h : M.record z = x
    · rw [ite_eq_left h]
      exact prod_congr rfl fun l _ => (ite_eq_left (congrFun h l)).symm
    obtain ⟨l, ne⟩ := not_forall.mp (mt funext h)
    rw [ite_eq_right h]
    exact (prod_eq_zero (mem_univ l) (ite_eq_right ne)).symm
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun z _ => cell z) ?_
  rw [← Fintype.prod_sum]
  refine prod_congr rfl fun l _ => ?_
  simpa only [sum_filter, localMass] using M.atom l (x l)

theorem physical_law (b : F2) (o : Reports m T) :
    M.raw b o = ∑ x, M.probabilityOf x * born (physical x) b o := by
  classical
  simp_rw [← M.product, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (M.record z)]
  · rw [ite_eq_left rfl]
  · intro a _ ne
    rw [ite_eq_right (Ne.symm ne), zero_mul]
  simp

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
