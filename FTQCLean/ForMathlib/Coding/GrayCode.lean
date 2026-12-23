/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.Group.Nat

/-!
# The reflected binary Gray code

`gray (k + 1)` lists `0 ⬝ gray k` followed by `1 ⬝ (gray k)ᵣₑᵥ`.

* `GrayCode.length_gray`, `GrayCode.mem_gray`, `GrayCode.nodup_gray`: `gray k` lists each of the
  `2ᵏ` binary words of length `k` exactly once.
* `GrayCode.chain_gray`: consecutive words are at Hamming distance `1`.
* `GrayCode.cyclic`: so are the last and the first word (for `k ≥ 1`); the Gray code is a
  Hamiltonian cycle of the hypercube.

## References

* F. Gray, *Pulse code communication*, US Patent 2,632,058 (1953).
-/

namespace GrayCode

open List

/-- The Hamming distance of two words. -/
def hd : List Bool → List Bool → ℕ
  | a :: l, b :: l' => (if a = b then 0 else 1) + hd l l'
  | _, _ => 0

theorem hd_self (l : List Bool) : hd l l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hd, ih]

theorem hd_comm (l l' : List Bool) : hd l l' = hd l' l := by
  induction l generalizing l' with
  | nil => cases l' <;> rfl
  | cons a l ih =>
    cases l' with
    | nil => rfl
    | cons b l' => simp only [hd, ih l', eq_comm]

theorem hd_cons_same (c : Bool) (l l' : List Bool) : hd (c :: l) (c :: l') = hd l l' := by
  simp [hd]

/-- The reflected Gray code. -/
def gray : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (gray k).map (false :: ·) ++ (gray k).reverse.map (true :: ·)

theorem length_gray (k : ℕ) : (gray k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gray, ih, pow_succ]; omega

theorem mem_gray {k : ℕ} {w : List Bool} : w ∈ gray k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [gray]
  | succ k ih =>
    cases w with
    | nil => simp [gray]
    | cons b w => cases b <;> simp [gray, ih]

theorem nodup_gray (k : ℕ) : (gray k).Nodup := by
  induction k with
  | zero => simp [gray]
  | succ k ih =>
    rw [gray, nodup_append]
    refine ⟨ih.map fun _ _ h => (cons.inj h).2, (nodup_reverse.2 ih).map
      fun _ _ h => (cons.inj h).2, ?_⟩
    intro a ha b hb
    simp only [mem_map] at ha hb
    obtain ⟨u, -, rfl⟩ := ha
    obtain ⟨v, -, rfl⟩ := hb
    simp

theorem head?_gray (k : ℕ) : (gray k).head? = some (replicate k false) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gray, head?_append, ih, replicate_succ]

/-- The last word: `1 0 ⋯ 0`. -/
def lastWord : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: replicate k false

theorem getLast?_gray (k : ℕ) : (gray k).getLast? = some (lastWord k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [gray, getLast?_append, getLast?_map, getLast?_reverse, head?_gray]
    simp [lastWord]

/-- **Consecutive Gray codewords differ in one bit.** -/
theorem chain_gray (k : ℕ) : (gray k).IsChain (fun u v => hd u v = 1) := by
  induction k with
  | zero => simp [gray]
  | succ k ih =>
    rw [gray, isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [isChain_map]
      exact ih.imp fun a b h => by rw [hd_cons_same]; exact h
    · rw [isChain_map, isChain_reverse]
      exact ih.imp fun a b h => by rw [hd_cons_same, hd_comm]; exact h
    · intro x hx y hy
      rw [getLast?_map, getLast?_gray] at hx
      rw [head?_map, head?_reverse, getLast?_gray] at hy
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
      subst hx; subst hy
      simp [hd, hd_self]

/-- **The Gray code is cyclic.** -/
theorem cyclic (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v, (gray k).getLast? = some u ∧ (gray k).head? = some v ∧ hd u v = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨_, _, getLast?_gray _, head?_gray _, ?_⟩
  simp [lastWord, replicate_succ, hd, hd_self]

end GrayCode
