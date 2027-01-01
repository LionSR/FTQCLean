/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Reliability

/-!
# Information in the complete exposed record

Pass to the first w report pairs, before any classical compression.
The positive variation event is itself a legal decision. Thus the
bound applies to the entire visible record and automatically to
every statistic of it.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed

open ToggleLaw

private theorem positive_event {A : Type} [Fintype A] {f g : A → ℝ}
    (hf : IsProbDist f) (hg : IsProbDist g) :
    ∃ s : Finset A, statDist f g = ∑ a ∈ s, f a - ∑ a ∈ s, g a := by
  classical
  let s := univ.filter fun a => g a ≤ f a
  have eq (a : A) : |f a - g a| = (if a ∈ s then 2 * (f a - g a) else 0) - (f a - g a) := by
    by_cases h : g a ≤ f a
    · rw [ite_eq_left (show a ∈ s from mem_filter.mpr ⟨mem_univ _, h⟩),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    rw [ite_eq_right (show a ∉ s from fun t => h (mem_filter.mp t).2),
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    ring
  refine ⟨s, ?_⟩
  unfold statDist
  simp_rw [eq, sum_sub_distrib, hf.sum_eq_one, hg.sum_eq_one, ← sum_filter,
    filter_mem_eq_inter, univ_inter, ← mul_sum, sum_sub_distrib]
  ring

abbrev Prefix (m w : ℕ) := Fin w → Reading m

variable {w : ℕ} (hw : w ≤ T + 1)

def cut (o : Reports m T) : Prefix m w := fun i => o (i.castLE hw)

theorem prefix_eq {u v : Reports m T}
    (seen : ∀ i : Fin (T + 1), i.val < w → u i = v i) : cut hw u = cut hw v :=
  funext fun i => seen _ i.isLt

open scoped Classical in
noncomputable def announce (s : Finset (Prefix m w)) : Decision m T w :=
  deterministic (D := fun o => if cut hw o ∈ s then 0 else 1) fun u v seen => by
    simp only [prefix_eq hw seen]

namespace Source

variable {A : Type} [Fintype A] (M : Source A)

open scoped Classical in
noncomputable def observed (b : F2) (z : Prefix m w) :=
  ∑ o : Reports m T with cut hw o = z, M.raw b o

theorem observed_mass (s : Finset (Prefix m w)) (b : F2) :
    ∑ z ∈ s, M.observed hw b z = M.law (announce hw s) b 0 := by
  classical
  unfold observed law
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : cut hw o ∈ s <;> simp [announce, deterministic, h]

theorem observed_prob (b : F2) : IsProbDist (M.observed (m := m) hw b) := by
  classical
  constructor
  · exact fun _ => sum_nonneg fun o _ => (M.raw_prob b).nonneg o
  simp only [observed, sum_filter]
  rw [sum_comm]
  simpa using (M.raw_prob (m := m) (T := T) b).sum_eq_one

theorem prefix_distance :
    statDist (M.observed (m := m) hw 0) (M.observed hw 1) ≤ contrast M.rate (Fin w) ^ (m + 1) := by
  obtain ⟨s, e⟩ := positive_event (M.observed_prob (m := m) hw 0) (M.observed_prob hw 1)
  rw [e, observed_mass, observed_mass]
  exact (le_abs_self _).trans (M.influence _ hw _)

end Source

end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
