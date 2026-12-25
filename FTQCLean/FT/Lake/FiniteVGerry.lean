/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.FiniteV
import FTQCLean.FT.Lake.InfDecouple

/-!
# A kinematic lower bound on the decoding time, at any speed

For any decoder that flips only edges next to an anyon (`LakeFin.LocalRule`, which holds for Lake's
automaton at every speed `v`, `LakeFin.localRule_run`): an error edge at distance more than `d`
from every anyon is still an error `d` steps later, so the decoder has not finished by then.

* `LakeFin.LocalRule.mem_of_far`: the edge persists.
* `LakeFin.LocalRule.anyons_ne_empty_of_far`: anyons remain at time `t₀ + d`.

This reduces a lower bound on the decoding time of the Gerrymandered pattern at finite `v` to the
existence, at one time `t₀`, of an error edge at distance `d` from all anyons.
-/

open Finset LakeInf

namespace LakeFin

variable {Es : ℕ → Finset ℤ}

/-- Every anyon is at distance more than `d` from the edge `⟨e, e+1⟩`: it lies at or left of
`e - d`, or at or right of `e + 1 + d`. -/
def FarFrom (A : Finset ℤ) (e : ℤ) (d : ℕ) : Prop := ∀ x ∈ A, x + d ≤ e ∨ e + 1 + d ≤ x

theorem LocalRule.far_succ (h : LocalRule Es) {t : ℕ} {e : ℤ} {d : ℕ}
    (hf : FarFrom (anyons (Es t)) e (d + 1)) :
    (e ∈ Es (t + 1) ↔ e ∈ Es t) ∧ FarFrom (anyons (Es (t + 1))) e d := by
  constructor
  · rcases h t e with h1 | h1 | h1
    · exact h1
    · have := hf e h1; push_cast at this; omega
    · have := hf (e + 1) h1; push_cast at this; omega
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h.near hy
    have := hf x hx
    rw [abs_le] at hxy
    push_cast at this
    omega

/-- **An error edge far from every anyon persists.** -/
theorem LocalRule.mem_of_far (h : LocalRule Es) {t : ℕ} {e : ℤ} :
    ∀ {d : ℕ}, FarFrom (anyons (Es t)) e d → e ∈ Es t → ∀ j ≤ d, e ∈ Es (t + j)
  | d, hf, he, j, hj => by
    induction j generalizing d with
    | zero => simpa using he
    | succ j ih =>
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      -- shift the start by one step
      have hfar : ∀ i ≤ j, FarFrom (anyons (Es (t + i))) e (d' + 1 - i) ∧ e ∈ Es (t + i) := by
        intro i hi
        induction i with
        | zero => simpa using ⟨hf, he⟩
        | succ i ihi =>
          obtain ⟨hfi, hei⟩ := ihi (by omega)
          have hfi' : FarFrom (anyons (Es (t + i))) e ((d' - i) + 1) := by
            rwa [show d' + 1 - i = d' - i + 1 by omega] at hfi
          obtain ⟨h1, h2⟩ := h.far_succ hfi'
          rw [show t + (i + 1) = t + i + 1 by ring]
          exact ⟨by rwa [show d' + 1 - (i + 1) = d' - i by omega], h1.2 hei⟩
      obtain ⟨hfj, hej⟩ := hfar j le_rfl
      have hfj' : FarFrom (anyons (Es (t + j))) e ((d' - j) + 1) := by
        rwa [show d' + 1 - j = d' - j + 1 by omega] at hfj
      rw [show t + (j + 1) = t + j + 1 by ring]
      exact (h.far_succ hfj').1.2 hej

/-- **Anyons remain while a far error edge persists**: if some error edge is at distance more
than `d` from every anyon at time `t`, anyons remain at every time up to `t + d`. -/
theorem LocalRule.anyons_ne_empty_of_far (h : LocalRule Es) {t : ℕ} {e : ℤ} {d : ℕ}
    (hf : FarFrom (anyons (Es t)) e d) (he : e ∈ Es t) {j : ℕ} (hj : j ≤ d) :
    anyons (Es (t + j)) ≠ ∅ := fun h0 => by
  have := eq_empty_of_anyons_eq_empty h0
  have hm := h.mem_of_far hf he j hj
  rw [this] at hm
  simp at hm

end LakeFin
