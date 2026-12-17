/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Ring

/-!
# Upward local LYM inequality

This proves the upward local LYM inequality, a TODO in `Mathlib.Combinatorics.SetFamily.LYM`.
The proof applies the downward version to the family of complements, using
`shadow_compls : ∂ 𝒜ᶜˢ = (∂⁺ 𝒜)ᶜˢ`.

* `UpwardLYM.card_mul_le_card_upShadow_mul` : `|𝒜| (n - r) ≤ |∂⁺ 𝒜| (r + 1)`.
* `UpwardLYM.card_div_choose_le_card_upShadow_div_choose` :
  `|𝒜| / C(n, r) ≤ |∂⁺ 𝒜| / C(n, r + 1)`.
* `UpwardLYM.card_div_choose_le_iterate` : the same for the iterated upper shadow `∂⁺^[k]`.
-/

open Finset Nat
open scoped FinsetFamily

namespace UpwardLYM

variable {α : Type*} [DecidableEq α] [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ}

/-- The upward **local LYM inequality**, with cancelled denominators:
`|𝒜| (n - r) ≤ |∂⁺ 𝒜| (r + 1)` for an `r`-uniform family `𝒜`. -/
theorem card_mul_le_card_upShadow_mul (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    #𝒜 * (Fintype.card α - r) ≤ #(∂⁺ 𝒜) * (r + 1) := by
  rcases le_or_gt r (Fintype.card α) with hr | hr
  · have h := card_mul_le_card_shadow_mul h𝒜.compls
    rw [card_compls, shadow_compls, card_compls] at h
    convert h using 2
    omega
  · rw [Nat.sub_eq_zero_of_le hr.le, mul_zero]
    exact Nat.zero_le _

/-- The upward **local LYM inequality**: `𝒜` takes up less of `α^(r)` than `∂⁺ 𝒜` takes up
of `α^(r + 1)`. -/
theorem card_div_choose_le_card_upShadow_div_choose {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (hr : r < Fintype.card α) (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    (#𝒜 : 𝕜) / (Fintype.card α).choose r ≤ #(∂⁺ 𝒜) / (Fintype.card α).choose (r + 1) := by
  set n := Fintype.card α
  have h := card_mul_le_card_upShadow_mul h𝒜
  have hc : n.choose (r + 1) * (r + 1) = n.choose r * (n - r) := choose_succ_right_eq n r
  have h1 : (0 : 𝕜) < n.choose r := by exact_mod_cast Nat.choose_pos hr.le
  have h2 : (0 : 𝕜) < n.choose (r + 1) := by exact_mod_cast Nat.choose_pos hr
  rw [div_le_div_iff₀ h1 h2]
  have h3 : (0 : 𝕜) < (n - r : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have hc' : (n.choose (r + 1) : 𝕜) * (r + 1) = n.choose r * (n - r : ℕ) := by exact_mod_cast hc
  have h' : (#𝒜 : 𝕜) * (n - r : ℕ) ≤ #(∂⁺ 𝒜) * (r + 1) := by exact_mod_cast h
  refine le_of_mul_le_mul_right ?_ h3
  calc (#𝒜 : 𝕜) * n.choose (r + 1) * (n - r : ℕ)
      = (#𝒜 * (n - r : ℕ)) * n.choose (r + 1) := by ring
    _ ≤ (#(∂⁺ 𝒜) * (r + 1)) * n.choose (r + 1) := by gcongr; exact h2.le
    _ = #(∂⁺ 𝒜) * (n.choose r * (n - r : ℕ)) := by rw [← hc']; ring
    _ = #(∂⁺ 𝒜) * n.choose r * (n - r : ℕ) := by ring

/-- Iterated upward local LYM: the density of `∂⁺^[k] 𝒜` in `α^(r + k)` is at least that of
`𝒜` in `α^(r)`, as long as `r + k ≤ n`. -/
theorem card_div_choose_le_iterate {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    ∀ k, r + k ≤ Fintype.card α →
      (#𝒜 : 𝕜) / (Fintype.card α).choose r ≤
        #(∂⁺^[k] 𝒜) / (Fintype.card α).choose (r + k)
  | 0, _ => le_rfl
  | k + 1, hk => by
    have ih := card_div_choose_le_iterate (𝕜 := 𝕜) h𝒜 k (by omega)
    have hs : ((∂⁺^[k] 𝒜 : Finset (Finset α)) : Set (Finset α)).Sized (r + k) := by
      clear ih hk
      induction k with
      | zero => simpa using h𝒜
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact ihk.upShadow
    refine ih.trans ?_
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact card_div_choose_le_card_upShadow_div_choose (by omega) hs

end UpwardLYM
