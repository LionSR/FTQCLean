/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfRuns

/-!
# Anyons move at most one site per step

For the decoder `LakeInf.step` (instantaneous messages): every anyon after a step is within
distance one of an anyon before it, and an edge is flipped only next to an anyon. Hence an error
edge at distance more than `t` from every anyon is still an error after `t` steps, and the
configuration is not decoded before. A run of `b` error edges therefore needs at least `b / 2`
steps, whatever lies around it.

## Main results

* `exists_near_of_mem_anyons_step`: anyons move by at most one site per step.
* `mem_iterate_of_far`: an error edge far from all anyons survives.
* `anyons_iterate_ne_empty_of_far`: the configuration is not decoded while such an edge survives.
-/

open Finset

namespace LakeInf

theorem flips_near {E : Finset ℤ} {e : ℤ} (he : e ∈ flips E) :
    e ∈ anyons E ∨ e + 1 ∈ anyons E := by
  rcases mem_flips.1 he with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- An edge with no anyon at either end is not flipped. -/
theorem mem_step_of_far {E : Finset ℤ} {e : ℤ} (he : e ∈ E) (h1 : e ∉ anyons E)
    (h2 : e + 1 ∉ anyons E) : e ∈ step E := by
  rw [mem_step]
  exact ⟨fun _ hF => (flips_near hF).elim h1 h2, fun _ => he⟩

/-- **Anyons move at most one site per step.** -/
theorem exists_near_of_mem_anyons_step {E : Finset ℤ} {y : ℤ} (hy : y ∈ anyons (step E)) :
    ∃ x ∈ anyons E, |x - y| ≤ 1 := by
  by_contra hc
  push Not at hc
  have hfar : ∀ x ∈ anyons E, x ≠ y - 1 ∧ x ≠ y ∧ x ≠ y + 1 := by
    intro x hx
    have := hc x hx
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at this
  have hnot : ∀ e, (e = y - 1 ∨ e = y) → e ∉ flips E := by
    intro e he hF
    rcases flips_near hF with h | h
    · rcases he with rfl | rfl
      · exact (hfar _ h).1 rfl
      · exact (hfar _ h).2.1 rfl
    · rcases he with rfl | rfl
      · exact (hfar _ h).2.1 (by ring)
      · exact (hfar _ h).2.2 rfl
  have h1 : (y - 1 ∈ step E) ↔ (y - 1 ∈ E) := by
    rw [mem_step]; have := hnot (y - 1) (Or.inl rfl); tauto
  have h2 : (y ∈ step E) ↔ (y ∈ E) := by
    rw [mem_step]; have := hnot y (Or.inr rfl); tauto
  have hyE : y ∈ anyons E := by
    rw [mem_anyons] at hy ⊢
    simpa [h1, h2] using hy
  exact (hfar y hyE).2.1 rfl

/-- **An error edge at distance more than `t` from every anyon survives `t` steps.** -/
theorem mem_iterate_of_far {E : Finset ℤ} {e : ℤ} (he : e ∈ E) :
    ∀ t : ℕ, (∀ x ∈ anyons E, x + t < e ∨ e + 1 + t < x) → e ∈ step^[t] E := by
  intro t
  induction t generalizing E with
  | zero => intro _; exact he
  | succ t ih =>
    intro hfar
    rw [Function.iterate_succ_apply]
    apply ih
    · apply mem_step_of_far he
      · intro h; rcases hfar e h with h | h <;> push_cast at h <;> omega
      · intro h; rcases hfar (e + 1) h with h | h <;> push_cast at h <;> omega
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := exists_near_of_mem_anyons_step hy
      rcases hfar x hx with h | h <;> push_cast at h
      · left; rw [abs_le] at hxy; omega
      · right; rw [abs_le] at hxy; omega

/-- A nonempty finite error set has an anyon: the site after its largest edge. -/
theorem anyons_ne_empty_of_nonempty {E : Finset ℤ} (hE : E.Nonempty) : anyons E ≠ ∅ := by
  apply Finset.ne_empty_of_mem (a := E.max' hE + 1)
  rw [mem_anyons]
  have h1 : E.max' hE ∈ E := E.max'_mem hE
  have h2 : E.max' hE + 1 ∉ E := fun h => by
    have := E.le_max' _ h; omega
  simp [h1, h2]

/-- **Not decoded while a far error edge survives**: if `e ∈ E` and every anyon is at distance
more than `t` from the edge `e`, then after any `t' ≤ t` steps anyons remain. -/
theorem anyons_iterate_ne_empty_of_far {E : Finset ℤ} {e : ℤ} (he : e ∈ E) {t : ℕ}
    (hfar : ∀ x ∈ anyons E, x + t < e ∨ e + 1 + t < x) {t' : ℕ} (ht' : t' ≤ t) :
    anyons (step^[t'] E) ≠ ∅ :=
  anyons_ne_empty_of_nonempty ⟨e, mem_iterate_of_far he t' fun x hx => by
    rcases hfar x hx with h | h
    · left; omega
    · right; omega⟩

end LakeInf
