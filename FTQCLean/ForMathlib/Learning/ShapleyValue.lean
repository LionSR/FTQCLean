/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Interval

/-!
# The Shapley value

A cooperative game on a finite set of players `N` is a function `v : Finset N → ℝ` (the worth
of each coalition). For an ordering `π : N ≃ Fin n` of the players, player `i`'s
**marginal contribution** is `v(P ∪ {i}) - v(P)`, where `P` is the set of players before `i`.
The **Shapley value** `ShapleyValue.shapley v i` is the average marginal contribution over all
`n!` orderings.

* `ShapleyValue.sum_marginal`: along any ordering the marginal contributions telescope to
  `v(N) - v(∅)`.
* `ShapleyValue.efficiency`: `∑ᵢ φᵢ(v) = v(N) - v(∅)`.
* `ShapleyValue.null_player`: a player who never contributes gets `0`.
* `ShapleyValue.symmetry`: if swapping `i` and `j` leaves `v` invariant, `φᵢ = φⱼ`.
* `ShapleyValue.linear`: `φ` is linear in `v`.

These are Shapley's axioms, and they characterise `φ`:

* `ShapleyValue.sum_dividend`: Möbius inversion, `v R = ∑_{T ⊆ R} d_T` with the Harsanyi
  dividends `d_T = ∑_{S ⊆ T} (-1)^{|T∖S|} v S`; equivalently `v` is a combination of
  unanimity games (`ShapleyValue.decomp`).
* `ShapleyValue.unanimity_value`: the axioms force `ψ(u_T) i = 1/|T|` for `i ∈ T` and `0`
  otherwise.
* `ShapleyValue.unique` (**Shapley 1953**): every value satisfying linearity, null player,
  symmetry and efficiency is the Shapley value.

## References

* L. S. Shapley, *A value for n-person games*, Contributions to the Theory of Games II (1953).
* M. Maschler, E. Solan, S. Zamir, *Game Theory*, CUP 2013, Ch. 18.
-/

open Finset

namespace ShapleyValue

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Orderings of the players. -/
abbrev Order (N : Type*) [Fintype N] := N ≃ Fin (Fintype.card N)

/-- The players before `i` in the ordering `π`. -/
def pred (π : Order N) (i : N) : Finset N := {j | π j < π i}

/-- Marginal contribution of `i` in the ordering `π`. -/
def marginal (v : Finset N → ℝ) (π : Order N) (i : N) : ℝ :=
  v (insert i (pred π i)) - v (pred π i)

/-- The Shapley value. -/
noncomputable def shapley (v : Finset N → ℝ) (i : N) : ℝ :=
  (∑ π : Order N, marginal v π i) / Fintype.card (Order N)

/-- The first `k` players of `π`. -/
def initial (π : Order N) (k : ℕ) : Finset N := {j | (π j : ℕ) < k}

omit [DecidableEq N] in
theorem pred_eq (π : Order N) (i : N) : pred π i = initial π (π i) := by
  ext j
  simp only [pred, initial, mem_filter, mem_univ, true_and]
  exact Fin.lt_def

theorem insert_pred_eq (π : Order N) (i : N) : insert i (pred π i) = initial π (π i + 1) := by
  ext j
  simp only [pred, initial, mem_insert, mem_filter, mem_univ, true_and, Fin.lt_def]
  constructor
  · rintro (rfl | h) <;> omega
  · intro h
    rcases Nat.lt_or_ge (π j : ℕ) (π i) with h' | h'
    · exact Or.inr h'
    · left
      exact π.injective (Fin.ext (by omega))

omit [DecidableEq N] in
theorem initial_zero (π : Order N) : initial π 0 = ∅ := by
  ext j; simp [initial]

omit [DecidableEq N] in
theorem initial_card (π : Order N) : initial π (Fintype.card N) = univ := by
  ext j; simp [initial]

/-- Marginal contributions along an ordering telescope. -/
theorem sum_marginal (v : Finset N → ℝ) (π : Order N) :
    ∑ i, marginal v π i = v univ - v ∅ := by
  have h : ∀ i, marginal v π i =
      (fun k : ℕ => v (initial π (k + 1)) - v (initial π k)) (π i) := by
    intro i; rw [marginal, insert_pred_eq, pred_eq]
  rw [sum_congr rfl fun i _ => h i,
    Equiv.sum_comp π (fun k : Fin _ => v (initial π (k + 1)) - v (initial π k)),
    Fin.sum_univ_eq_sum_range (fun k => v (initial π (k + 1)) - v (initial π k)),
    sum_range_sub (fun k => v (initial π k)), initial_card, initial_zero]

theorem card_order_pos : (0 : ℝ) < Fintype.card (Order N) := by
  have : Nonempty (Order N) := ⟨Fintype.equivFin N⟩
  exact_mod_cast Fintype.card_pos

/-- **Efficiency**. -/
theorem efficiency (v : Finset N → ℝ) : ∑ i, shapley v i = v univ - v ∅ := by
  simp only [shapley, ← sum_div]
  rw [sum_comm]
  simp only [sum_marginal, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ card_order_pos.ne']

/-- **Null player**. -/
theorem null_player (v : Finset N → ℝ) (i : N) (h : ∀ S, v (insert i S) = v S) :
    shapley v i = 0 := by
  simp [shapley, marginal, h]

/-- **Linearity**. -/
theorem linear (a : ℝ) (v w : Finset N → ℝ) (i : N) :
    shapley (fun S => a * v S + w S) i = a * shapley v i + shapley w i := by
  simp only [shapley, marginal]
  rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun π _ => by ring

/-- Reordering by the transposition of `i` and `j`. -/
def swapOrder (i j : N) (π : Order N) : Order N := (Equiv.swap i j).trans π

theorem pred_swapOrder (i j : N) (π : Order N) :
    pred (swapOrder i j π) j = (pred π i).map (Equiv.swap i j).toEmbedding := by
  ext k
  simp only [pred, swapOrder, Equiv.trans_apply, Equiv.swap_apply_right, mem_filter, mem_univ,
    true_and, mem_map_equiv, Equiv.symm_swap]

/-- **Symmetry**: players that can be swapped without changing `v` get the same value. -/
theorem symmetry (v : Finset N → ℝ) (i j : N)
    (h : ∀ S, v (S.map (Equiv.swap i j).toEmbedding) = v S) : shapley v j = shapley v i := by
  have hm : ∀ π, marginal v (swapOrder i j π) j = marginal v π i := by
    intro π
    rw [marginal, marginal, pred_swapOrder, h]
    congr 1
    rw [← h (insert i (pred π i)), map_insert]
    simp
  have hbij : ∑ π : Order N, marginal v (swapOrder i j π) j = ∑ π : Order N, marginal v π j := by
    refine Fintype.sum_equiv
      { toFun := swapOrder i j, invFun := swapOrder i j,
        left_inv := fun π => by ext x; simp [swapOrder],
        right_inv := fun π => by ext x; simp [swapOrder] } _ _ fun _ => rfl
  simp only [shapley, ← hbij, hm]

section Uniqueness

/-- The unanimity game of `T`: a coalition is worth `1` iff it contains `T`. -/
def unanimity (T S : Finset N) : ℝ := if T ⊆ S then 1 else 0

omit [Fintype N] in
theorem alt_sum_Icc {S R : Finset N} (h : S ⊆ R) :
    ∑ T ∈ Icc S R, (-1 : ℝ) ^ (#T - #S) = if S = R then 1 else 0 := by
  rw [Icc_eq_image_powerset h, sum_image]
  · have e : ∀ U ∈ (R \ S).powerset, (-1 : ℝ) ^ (#(S ∪ U) - #S) = (-1 : ℝ) ^ #U := by
      intro U hU
      have hd : Disjoint S U := disjoint_of_subset_right (mem_powerset.mp hU) disjoint_sdiff
      rw [card_union_of_disjoint hd, Nat.add_sub_cancel_left]
    rw [sum_congr rfl e]
    have h1 := sum_powerset_neg_one_pow_card (x := R \ S)
    have hc : ((∑ m ∈ (R \ S).powerset, (-1 : ℤ) ^ #m : ℤ) : ℝ) =
        ∑ m ∈ (R \ S).powerset, (-1 : ℝ) ^ #m := by
      simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [← hc, h1]
    have hiff : R \ S = ∅ ↔ S = R := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h' => subset_antisymm h h', fun h' => h' ▸ subset_refl _⟩
    by_cases hSR : S = R
    · simp [hSR]
    · simp [show ¬ R \ S = ∅ from fun h' => hSR (hiff.mp h'), hSR]
  · intro U hU U' hU' hUU'
    have hd : Disjoint S U :=
      disjoint_of_subset_right (mem_powerset.mp (mem_coe.mp hU)) disjoint_sdiff
    have hd' : Disjoint S U' :=
      disjoint_of_subset_right (mem_powerset.mp (mem_coe.mp hU')) disjoint_sdiff
    have hUU'' : S ∪ U = S ∪ U' := hUU'
    calc U = (S ∪ U) \ S := (union_sdiff_cancel_left hd).symm
      _ = (S ∪ U') \ S := by rw [hUU'']
      _ = U' := union_sdiff_cancel_left hd'

/-- Harsanyi dividends. -/
def dividend (v : Finset N → ℝ) (T : Finset N) : ℝ :=
  ∑ S ∈ T.powerset, (-1 : ℝ) ^ (#T - #S) * v S

omit [Fintype N] [DecidableEq N] in
/-- **Möbius inversion** on the Boolean lattice. -/
theorem sum_dividend (v : Finset N → ℝ) (R : Finset N) :
    ∑ T ∈ R.powerset, dividend v T = v R := by
  classical
  simp only [dividend]
  rw [sum_comm' (t' := R.powerset) (s' := fun S => Icc S R) (fun T S => by
    simp only [mem_powerset, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h2, h1⟩, h2.trans h1⟩, fun ⟨⟨h1, h2⟩, _⟩ => ⟨h2, h1⟩⟩)]
  simp only [← sum_mul]
  rw [sum_congr rfl fun S hS => by rw [alt_sum_Icc (mem_powerset.mp hS)]]
  simp

/-- Every game is a combination of unanimity games. -/
theorem decomp (v : Finset N → ℝ) (R : Finset N) :
    v R = ∑ T, dividend v T * unanimity T R := by
  have h : ∑ T, dividend v T * unanimity T R = ∑ T ∈ R.powerset, dividend v T := by
    simp only [unanimity, mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    congr 1
    ext T; simp
  rw [h, sum_dividend]

/-- Shapley's axioms for a value `ψ`. -/
structure Axioms (ψ : (Finset N → ℝ) → N → ℝ) : Prop where
  linear : ∀ (a : ℝ) (v w : Finset N → ℝ) i, ψ (fun S => a * v S + w S) i = a * ψ v i + ψ w i
  null : ∀ v i, (∀ S, v (insert i S) = v S) → ψ v i = 0
  symm : ∀ v i j, (∀ S, v (S.map (Equiv.swap i j).toEmbedding) = v S) → ψ v j = ψ v i
  eff : ∀ v, ∑ i, ψ v i = v univ - v ∅

theorem shapley_axioms : Axioms (shapley (N := N)) :=
  ⟨linear, null_player, symmetry, efficiency⟩

variable {ψ : (Finset N → ℝ) → N → ℝ}

theorem Axioms.zero (hψ : Axioms ψ) (i : N) : ψ (fun _ => 0) i = 0 := by
  have := hψ.linear 1 (fun _ => 0) (fun _ => 0) i
  simp only [mul_zero, add_zero, one_mul] at this
  linarith

theorem Axioms.sum (hψ : Axioms ψ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → Finset N → ℝ) (i : N) :
    ψ (fun S => ∑ t ∈ s, c t * g t S) i = ∑ t ∈ s, c t * ψ (g t) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact hψ.zero i
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [hψ.linear (c a) (g a) (fun S => ∑ t ∈ s, c t * g t S) i, ih]

omit [Fintype N] in
theorem swap_mem {T : Finset N} {i j : N} (hi : i ∈ T) (hj : j ∈ T) {x : N} (hx : x ∈ T) :
    Equiv.swap i j x ∈ T := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

/-- The axioms determine the value of unanimity games. -/
theorem unanimity_value (hψ : Axioms ψ) (T : Finset N) (i : N) :
    ψ (unanimity T) i = if T = ∅ then 0 else if i ∈ T then (1 : ℝ) / #T else 0 := by
  -- players outside `T` are null
  have hnull : ∀ j, j ∉ T → ψ (unanimity T) j = 0 := by
    intro j hj
    refine hψ.null _ j fun S => ?_
    simp only [unanimity]
    congr 1
    refine propext ⟨fun h x hx => ?_, fun h => h.trans (subset_insert _ _)⟩
    rcases mem_insert.mp (h hx) with rfl | h'
    · exact absurd hx hj
    · exact h'
  by_cases hT : T = ∅
  · subst hT
    simp only [↓reduceIte]
    exact hψ.null _ i fun S => by simp [unanimity]
  simp only [hT, ↓reduceIte]
  by_cases hi : i ∈ T
  · simp only [hi, ↓reduceIte]
    -- all members of `T` get the same value
    have hsym : ∀ j ∈ T, ψ (unanimity T) j = ψ (unanimity T) i := by
      intro j hj
      refine hψ.symm _ i j fun S => ?_
      simp only [unanimity]
      congr 1
      refine propext ⟨fun h x hx => ?_, fun h x hx => ?_⟩
      · have := h (swap_mem hi hj hx)
        rw [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self] at this
        exact this
      · rw [mem_map_equiv, Equiv.symm_swap]
        exact h (swap_mem hi hj hx)
    have heff := hψ.eff (unanimity T)
    have h1 : unanimity T univ - unanimity T ∅ = 1 := by
      simp [unanimity, subset_empty, hT]
    have h2 : ∑ j, ψ (unanimity T) j = #T * ψ (unanimity T) i := by
      rw [← sum_add_sum_compl T, sum_congr rfl hsym, sum_const, nsmul_eq_mul,
        sum_congr rfl fun j hj => hnull j (mem_compl.mp hj), sum_const_zero, add_zero]
    have hTpos : (0 : ℝ) < #T := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hT)
    rw [eq_div_iff hTpos.ne', mul_comm]
    linarith
  · simp only [hi, ↓reduceIte]
    exact hnull i hi

/-- **Uniqueness of the Shapley value** (Shapley 1953). -/
theorem unique (hψ : Axioms ψ) (v : Finset N → ℝ) (i : N) : ψ v i = shapley v i := by
  have key : ∀ φ : (Finset N → ℝ) → N → ℝ, Axioms φ → φ v i =
      ∑ T, dividend v T * (if T = ∅ then 0 else if i ∈ T then 1 / (#T : ℝ) else 0) := by
    intro φ hφ
    have hv : v = fun S => ∑ T, dividend v T * unanimity T S := funext (decomp v)
    conv_lhs => rw [hv]
    rw [hφ.sum]
    exact sum_congr rfl fun T _ => by rw [unanimity_value hφ]
  rw [key ψ hψ, key _ shapley_axioms]

end Uniqueness

end ShapleyValue
