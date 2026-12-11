/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SpragueGrundy

/-!
# Subtraction games

In the subtraction game with subtraction set `{1, …, k}`, a move removes between `1` and `k`
tokens from a single pile. Equivalently, from a pile of size `n` one may move to any `m` with
`n - k ≤ m < n`.

* `Impartial.grundy_subtraction`: the Grundy value of a pile of size `n` is `n % (k + 1)`.
* `Impartial.subtraction_win`: the player to move wins iff `k + 1 ∤ n`; the winning move takes
  `n % (k + 1)` tokens.
* `Impartial.grundy_le_card`: in any impartial game the Grundy value of a position is at most
  its number of options.

## References

* E. R. Berlekamp, J. H. Conway, R. K. Guy, *Winning Ways for your Mathematical Plays*, 2nd ed.,
  A K Peters (2001), Chapter 4.
-/

open Finset

namespace Impartial

/-- The subtraction game with subtraction set `{1, …, k}`. -/
def subtraction (k : ℕ) : Impartial ℕ where
  moves n := Ico (n - k) n
  rank := id
  rank_lt h := (mem_Ico.1 h).2

/-- **Grundy values of the subtraction game.** -/
theorem grundy_subtraction (k n : ℕ) : (subtraction k).grundy n = n % (k + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [grundy_eq]
    have hopt : (subtraction k).moves n = Ico (n - k) n := rfl
    apply mex_eq_of
    · rw [hopt]
      intro hmem
      obtain ⟨m, hm, he⟩ := mem_image.1 hmem
      obtain ⟨hm1, hm2⟩ := mem_Ico.1 hm
      rw [ih m hm2] at he
      -- `m ≡ n (mod k+1)` with `0 < n - m ≤ k` is impossible
      have h1 : (n - m) % (k + 1) = 0 := Nat.sub_mod_eq_zero_of_mod_eq he.symm
      have h3 : n - m < k + 1 := by omega
      rw [Nat.mod_eq_of_lt h3] at h1
      omega
    · intro j hj
      have hr : n % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
      have hdiv := Nat.div_add_mod n (k + 1)
      generalize n % (k + 1) = r at hj hr hdiv
      generalize n / (k + 1) = q at hdiv
      rw [hopt]
      have e : n - (r - j) = j + (k + 1) * q := by omega
      refine mem_image.2 ⟨n - (r - j), mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
      rw [ih _ (by omega), e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Winning positions of the subtraction game.** -/
theorem subtraction_win (k n : ℕ) : (subtraction k).Win n ↔ ¬(k + 1 ∣ n) := by
  rw [win_iff, grundy_subtraction, Nat.dvd_iff_mod_eq_zero]

/-- **The Grundy value is at most the number of options.** -/
theorem grundy_le_card {α : Type*} (G : Impartial α) (x : α) :
    G.grundy x ≤ #(G.moves x) := by
  rw [grundy_eq]
  by_contra h
  push Not at h
  have hsub : range (#(G.moves x) + 1) ⊆ (G.moves x).image G.grundy := fun n hn =>
    mem_of_lt_mex (lt_of_le_of_lt (Nat.lt_succ_iff.1 (mem_range.1 hn)) h)
  have := card_le_card hsub
  rw [card_range] at this
  have := card_image_le (s := G.moves x) (f := G.grundy)
  omega

end Impartial
