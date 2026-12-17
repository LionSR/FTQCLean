/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SmithRule
import Mathlib.Data.Finset.Max

/-!
# Jackson's rule: earliest due date first minimises the maximum lateness

Jobs `i ∈ ι` with processing times `p i ≥ 0` and due dates `d i` run on one machine in the order
of a ranking `ρ : ι → ℕ`; job `j` completes at `C ρ j = ∑_{ρ i ≤ ρ j} p i` and has lateness
`C ρ j - d j`.

* `JacksonRule.edd_le` (Jackson 1955): in an earliest-due-date order `σ`, the lateness of every
  job is at most the lateness of some job in any other order `ρ`: the jobs completed by `j` under
  `σ` all have due dates `≤ d j`, and the last of them under `ρ` completes no earlier.
* `JacksonRule.edd_optimal`: hence EDD minimises the maximum lateness, and
  `JacksonRule.edd_feasible`: if some order meets all due dates, EDD does.
* `JacksonRule.exists_edd`: an EDD order exists.

## References

* J. R. Jackson, *Scheduling a production line to minimize maximum tardiness*, Research Report
  43, UCLA (1955).
-/

namespace JacksonRule

open Finset

variable {ι : Type*} [Fintype ι] (p d : ι → ℝ)

/-- Completion time of job `j` in the order `ρ`. -/
noncomputable def C (ρ : ι → ℕ) (j : ι) : ℝ := ∑ i ∈ univ.filter (fun i => ρ i ≤ ρ j), p i

variable {p d}

/-- **Jackson's exchange bound.** -/
theorem edd_le (hp : ∀ i, 0 ≤ p i) {σ : ι → ℕ} (hσ : Function.Injective σ)
    (hedd : ∀ i j, σ i < σ j → d i ≤ d j) (ρ : ι → ℕ) (j : ι) :
    ∃ k, C p σ j - d j ≤ C p ρ k - d k := by
  set J := univ.filter fun i => σ i ≤ σ j
  have hJ : J.Nonempty := ⟨j, by simp [J]⟩
  obtain ⟨k, hkJ, hkmax⟩ := exists_max_image J ρ hJ
  refine ⟨k, ?_⟩
  have hdk : d k ≤ d j := by
    have := (mem_filter.mp hkJ).2
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact hedd k j h
    · rw [hσ h]
  have hC : C p σ j ≤ C p ρ k :=
    sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨mem_univ _, hkmax i hi⟩)
      fun i _ _ => hp i
  linarith

/-- **EDD minimises the maximum lateness.** -/
theorem edd_optimal (hp : ∀ i, 0 ≤ p i) {σ : ι → ℕ} (hσ : Function.Injective σ)
    (hedd : ∀ i j, σ i < σ j → d i ≤ d j) (ρ : ι → ℕ) {M : ℝ}
    (hM : ∀ k, C p ρ k - d k ≤ M) (j : ι) : C p σ j - d j ≤ M := by
  obtain ⟨k, hk⟩ := edd_le hp hσ hedd ρ j
  exact hk.trans (hM k)

/-- **If any order meets all due dates, EDD does.** -/
theorem edd_feasible (hp : ∀ i, 0 ≤ p i) {σ : ι → ℕ} (hσ : Function.Injective σ)
    (hedd : ∀ i j, σ i < σ j → d i ≤ d j) (ρ : ι → ℕ) (hρ : ∀ k, C p ρ k ≤ d k) (j : ι) :
    C p σ j ≤ d j := by
  have := edd_optimal hp hσ hedd ρ (M := 0) (fun k => by linarith [hρ k]) j
  linarith

omit [Fintype ι] in
/-- **An EDD order exists.** -/
theorem exists_edd [Finite ι] (d : ι → ℝ) :
    ∃ σ : ι → ℕ, Function.Injective σ ∧ ∀ i j, σ i < σ j → d i ≤ d j := by
  obtain ⟨σ, hσ, h⟩ := SmithRule.exists_smith d (fun _ => 1) fun _ => one_pos
  exact ⟨σ, hσ, fun i j hij => by simpa using h i j hij⟩

end JacksonRule
