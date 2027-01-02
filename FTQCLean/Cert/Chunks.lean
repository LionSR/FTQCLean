/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Basic

/-!
# A Boolean test of a list, in chunks

A kernel decision of `l.all p = true` on a long list `l` keeps every intermediate term of the
evaluation until it ends. Checking the consecutive chunks `(l.drop (c * k)).take c` in separate
theorems keeps each decision small; `Chunks.all_of_chunks` puts them together.

## Main statements

* `Chunks.all_of_chunks`: `l.all p` from the tests of its chunks of length `c`.
* `Chunks.sum_of_chunks`: `l.sum` from the sums of its chunks of length `c`.
-/

namespace Chunks

/-- **A list passes a test if each of its chunks of length `c` does.** -/
theorem all_of_chunks {α : Type*} (p : α → Bool) (c : ℕ) :
    ∀ (K : ℕ) (l : List α), l.length ≤ c * K →
      (∀ k < K, ((l.drop (c * k)).take c).all p = true) → l.all p = true
  | 0, l, hl, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (by simpa using hl))
    subst this
    rfl
  | K + 1, l, hl, h => by
    rw [← List.take_append_drop c l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_chunks p c K _ ?_ fun k hk => ?_⟩
    · rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      omega
    · have := h (k + 1) (by omega)
      rwa [List.drop_drop, show c + c * k = c * (k + 1) by rw [Nat.mul_succ]; omega]

/-- **The sum of a list from the sums of its chunks of length `c`**, given as the list `v`. -/
theorem sum_of_chunks (c : ℕ) :
    ∀ (K : ℕ) (l v : List ℕ), v.length = K → l.length ≤ c * K →
      (∀ k < K, ((l.drop (c * k)).take c).sum = v.getD k 0) → l.sum = v.sum
  | 0, l, v, hv, hl, _ => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (by simpa using hl))
    have hv : v = [] := List.eq_nil_of_length_eq_zero hv
    subst hl hv
    rfl
  | K + 1, l, v, hv, hl, h => by
    obtain _ | ⟨v0, vs⟩ := v
    · simp at hv
    rw [← List.take_append_drop c l, List.sum_append, List.sum_cons]
    congr 1
    · simpa using h 0 (by omega)
    · refine sum_of_chunks c K _ vs (by simpa using hv) ?_ fun k hk => ?_
      · rw [List.length_drop]
        rw [Nat.mul_succ] at hl
        omega
      · have := h (k + 1) (by omega)
        rwa [List.drop_drop, show c + c * k = c * (k + 1) by rw [Nat.mul_succ]; omega]

end Chunks
