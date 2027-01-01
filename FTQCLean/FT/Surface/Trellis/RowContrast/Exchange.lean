/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Odds

/-!
# Exchange of a physical block with a fresh independent copy

An embedding fixes the block before sampling. Replacement commutes
with flips in disjoint blocks. Swapping the selected bits with a
fresh string is an involution and preserves joint product mass.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {I J : Type} [DecidableEq I] [Fintype J]
    (e : J ↪ I) (S : Finset I) (R : Finset J)

def region := univ.map e

def restrict := univ.filter fun j => e j ∈ S

def replace := (S \ region e) ∪ R.map e

omit [DecidableEq I] in
theorem entry (j : J) : e j ∈ region e := mem_map.mpr ⟨j, mem_univ j, rfl⟩

theorem at_entry (j : J) : e j ∈ replace e S R ↔ j ∈ R := by
  simp [replace, entry]

theorem off {i : I} (h : i ∉ region e) : i ∈ replace e S R ↔ i ∈ S := by
  have a : i ∉ R.map e := by
    intro t
    obtain ⟨j, _, rfl⟩ := mem_map.mp t
    exact h (entry e j)
  simp [replace, h, a]

theorem swap_back : replace e (replace e S R) (restrict e S) = S := by
  ext i
  by_cases h : i ∈ region e
  · obtain ⟨j, _, rfl⟩ := mem_map.mp h
    simp [at_entry, restrict]
  rw [off _ _ _ h, off _ _ _ h]

theorem read_back : restrict e (replace e S R) = R := by
  ext j
  simp [restrict, at_entry]

def swap : (Finset I × Finset J) ≃ (Finset I × Finset J) :=
  Function.Involutive.toPerm (f := fun v => (replace e v.1 v.2, restrict e v.1))
    (fun ⟨s, r⟩ => Prod.ext (swap_back e s r) (read_back e s r))

theorem opposite [DecidableEq J] : replace e S Rᶜ = change (region e) (replace e S R) := by
  ext i
  by_cases h : i ∈ region e
  · rw [here _ _ h]
    obtain ⟨j, _, rfl⟩ := mem_map.mp h
    simp [at_entry]
  rw [off _ _ _ h, away _ _ h, off _ _ _ h]

theorem commutes {B : Finset I} (h : Disjoint (region e) B) :
    replace e (change B S) R = change B (replace e S R) := by
  ext i
  by_cases a : i ∈ region e
  · rw [away _ _ (disjoint_left.mp h a)]
    obtain ⟨j, _, rfl⟩ := mem_map.mp a
    rw [at_entry, at_entry]
  rw [off _ _ _ a]
  by_cases b : i ∈ B
  · rw [here _ _ b, here _ _ b, off _ _ _ a]
  rw [away _ _ b, away _ _ b, off _ _ _ a]

variable [Fintype I] [DecidableEq J]

theorem factorize (p : ℝ) :
    faultWeight (fun _ => p) S =
      faultWeight (fun _ => p) (restrict e S) * ∏ i ∈ (region e)ᶜ, factor S p i := by
  rw [expand, expand, ← prod_mul_prod_compl (region e) (factor S p)]
  congr 1
  rw [region, prod_map]
  simp [factor, restrict]

theorem preserve (p : ℝ) :
    faultWeight (fun _ => p) (replace e S R) * faultWeight (fun _ => p) (restrict e S) =
      faultWeight (fun _ => p) S * faultWeight (fun _ => p) R := by
  rw [factorize e (replace e S R), read_back, factorize e S]
  have h : (∏ i ∈ (region e)ᶜ, factor (replace e S R) p i) =
      ∏ i ∈ (region e)ᶜ, factor S p i := by
    refine prod_congr rfl fun i hi => ?_
    simp only [factor, off e S R (mem_compl.mp hi)]
  rw [h]
  ring

end SurfaceComputation.ToggleLaw
