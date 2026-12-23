/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Log

/-!
# Binary search

Given a monotone predicate `p` on `ℕ` (once true, true forever), `BinarySearch.search p lo hi`
locates the first index in `[lo, hi)` where `p` holds, or returns `hi` if there is none, by
repeatedly testing the midpoint `m = (lo + hi) / 2`.

* `BinarySearch.search_spec`: the result `r` satisfies `lo ≤ r ≤ hi`, `¬ p i` for `lo ≤ i < r`,
  and `p r` when `r < hi`;
* `BinarySearch.steps_le`: at most `⌊log₂ (hi - lo)⌋ + 1` midpoint tests are made.

## References

* D. E. Knuth, *The Art of Computer Programming*, Vol. 3, §6.2.1.
-/

namespace BinarySearch

variable (p : ℕ → Prop) [DecidablePred p]

/-- Binary search for the first index in `[lo, hi)` satisfying `p`. -/
def search (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    if p ((lo + hi) / 2) then search lo ((lo + hi) / 2) else search ((lo + hi) / 2 + 1) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- The number of midpoint tests. -/
def steps (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    1 + if p ((lo + hi) / 2) then steps lo ((lo + hi) / 2) else steps ((lo + hi) / 2 + 1) hi
  else 0
termination_by hi - lo
decreasing_by all_goals omega

/-- The specification of the result. -/
def Spec (lo hi r : ℕ) : Prop := lo ≤ r ∧ r ≤ hi ∧ (∀ i, lo ≤ i → i < r → ¬ p i) ∧ (r < hi → p r)

/-- **Correctness of binary search** for a monotone predicate. -/
theorem search_spec (hp : Monotone p) (lo hi : ℕ) (hlo : lo ≤ hi) :
    Spec p lo hi (search p lo hi) := by
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [search]
    split_ifs with hlt hm
    · obtain ⟨h1, h2, h3, h4⟩ := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega)
        rfl
      refine ⟨h1, by omega, h3, fun hr => ?_⟩
      rcases (show search p lo ((lo + hi) / 2) < (lo + hi) / 2 ∨
          search p lo ((lo + hi) / 2) = (lo + hi) / 2 by omega) with hr' | hr'
      · exact h4 hr'
      · rw [hr']; exact hm
    · obtain ⟨h1, h2, h3, h4⟩ := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi
        (by omega) rfl
      refine ⟨by omega, h2, fun i hi1 hi2 hpi => ?_, h4⟩
      by_cases hi3 : (lo + hi) / 2 + 1 ≤ i
      · exact h3 i hi3 hi2 hpi
      · exact hm (hp (show i ≤ (lo + hi) / 2 by omega) hpi)
    · exact ⟨le_rfl, hlo, fun i h1 h2 => absurd h2 (by omega), fun h => absurd h (by omega)⟩

/-- **Logarithmic running time.** -/
theorem steps_le (lo hi : ℕ) : steps p lo hi ≤ Nat.log 2 (hi - lo) + 1 := by
  induction h : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ n ih =>
    rw [steps]
    split_ifs with hlt hm
    · -- left half has `⌊n / 2⌋` elements
      have hc := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl
      rcases Nat.lt_or_ge ((lo + hi) / 2 - lo) 1 with h0 | h0
      · have : steps p lo ((lo + hi) / 2) = 0 := by rw [steps]; simp; omega
        omega
      · have hle : (lo + hi) / 2 - lo ≤ n / 2 := by omega
        have := Nat.log_mono_right (b := 2) hle
        rw [Nat.log_div_base] at this
        have : 0 < Nat.log 2 n := Nat.log_pos Nat.one_lt_two (by omega)
        omega
    · have hc := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl
      rcases Nat.lt_or_ge (hi - ((lo + hi) / 2 + 1)) 1 with h0 | h0
      · have : steps p ((lo + hi) / 2 + 1) hi = 0 := by rw [steps]; simp; omega
        omega
      · have hle : hi - ((lo + hi) / 2 + 1) ≤ n / 2 := by omega
        have := Nat.log_mono_right (b := 2) hle
        rw [Nat.log_div_base] at this
        have : 0 < Nat.log 2 n := Nat.log_pos Nat.one_lt_two (by omega)
        omega
    · omega

end BinarySearch
