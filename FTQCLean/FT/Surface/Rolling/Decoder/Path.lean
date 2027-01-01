/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Expense

/-!
# The single-jump competitor

Keep the entire committed past. Put a prescribed correction x
at the cut and no later data increments. At each visible check
word, pay its exact discrepancy with the resulting frame.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
  {T : ℕ} (H : Matrix Q P F2) (r : Fin (T + 1) → Q → F2)
    (i b : ℕ) (f : Fault P Q T → F2) (x : P → F2)

def visible (T i b : ℕ) : Finset (Fin (T + 1)) :=
  univ.filter fun j => i ≤ j.val ∧ j.val < i + b + 1

def trial : Fault P Q T → F2
  | .inl (t, p) => if t.val < i then data f t p else if t.val = i then x p else 0
  | .inr (j, c) =>
      if j.val < i then flip f j c
      else if j.val < i + b + 1 then (r j + H *ᵥ (prior i f + x)) c else 0

theorem trial_prior : (chart H T).Agrees i f (trial H r i b f x) := by
  rintro (⟨t,p⟩|⟨j,c⟩) h
  · change t.val < i at h
    simp only [trial, ite_eq_left h, data]
  change j.val < i at h
  simp only [trial, ite_eq_left h, FrameDem.flip]

omit [Fintype Q] [DecidableEq Q] in
theorem trial_data (j : Fin (T + 2)) (h : i ≤ j.val) :
    data (trial H r i b f x) j = if j.val = i then x else 0 := by
  funext p
  simp [data, trial, not_lt.mpr h, ite_apply]

omit [Fintype Q] [DecidableEq Q] in
theorem trial_flip (j : Fin (T + 1)) (h : i ≤ j.val) :
    flip (trial H r i b f x) j = if j.val < i + b + 1 then r j + H *ᵥ (prior i f + x)
      else 0 := by
  funext c
  simp [FrameDem.flip, trial, not_lt.mpr h, ite_apply]

omit [Fintype Q] [DecidableEq Q] in
theorem trial_frame (j : Fin (T + 2)) (h : i ≤ j.val) :
    acc (trial H r i b f x) j = prior i f + x := by
  let t : Fin (T + 2) := ⟨i, by omega⟩
  have e : prior i f = prior i (trial H r i b f x) :=
    prior_eq i f (fun v hv => funext fun p => by simp only [data, trial, ite_eq_left hv])
  rw [decompose i _ j h, ← e]
  congr 1
  rw [movement, sum_eq_single_of_mem t (mem_filter.mpr ⟨mem_univ _, le_rfl, h⟩)]
  · rw [trial_data H r i b f x t le_rfl, ite_eq_left (show t.val = i from rfl)]
  intro u hu ne
  rw [trial_data _ _ _ _ _ _ _ (mem_filter.mp hu).2.1,
    ite_eq_right (show u.val ≠ i from fun e => ne (Fin.ext e))]

omit [Fintype Q] [DecidableEq Q] in
theorem trial_tracks (old : Tracks H r i f) : Tracks H r (i + b + 1) (trial H r i b f x) := by
  intro j hj
  by_cases h : j.val < i
  · have a : acc (trial H r i b f x) j.castSucc = acc f j.castSucc := by
      refine sum_congr rfl fun t ht => ?_
      have l : t.val < i := lt_of_le_of_lt (show t.val ≤ j.val from (mem_filter.mp ht).2) h
      funext p
      simp only [data, trial, ite_eq_left l]
    have u : FrameDem.flip (trial H r i b f x) j = FrameDem.flip f j := by
      funext c
      simp only [FrameDem.flip, trial, ite_eq_left h]
    rw [← old j h, FrameDem.record, FrameDem.record, a]
    simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, u]
  rw [FrameDem.record, trial_frame _ _ _ _ _ _ j.castSucc (le_of_not_gt h)]
  have u := trial_flip H r i b f x j (le_of_not_gt h)
  rw [ite_eq_left hj] at u
  simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, u]
  rw [add_left_comm, F2.vec_add_self, add_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
