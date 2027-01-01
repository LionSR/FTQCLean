/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.WeightFloor
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Gaps in the size of a binary projective self-orthogonal matrix

For the small-hole obstruction of Yu, Bierbrauer, Dong, Chen and
Oh, arXiv:0901.1968, Section IV, we give a short argument with a
more general conclusion. If all words of weight divisible by four
have weight at most `4b`, there are at most `8b` distinct nonzero
columns. Average the weights on just the doubly-even subcode.
At most one nonzero column can vanish there.

For nine or ten columns an 8-word is impossible, as its complement
would be one or two distinct nonzero vectors with zero sum.
-/

open Finset

namespace F2.WeightFloor.GramZero

variable {κ : Type*} [Fintype κ] {T : Finset (κ → F2)}

/-- The locations where a row combination takes value one. -/
def cut (T : Finset (κ → F2)) (u : κ → F2) := T.filter (fun x => u ⬝ᵥ x = 1)

omit [Fintype κ] in
theorem total (h : GramZero T) : ∑ x ∈ T, x = 0 := by
  funext i
  rw [Finset.sum_apply (M := fun _ => F2) i T (fun x => x)]
  refine (sum_congr rfl ?_).trans (h i i)
  intro x _
  rcases F2.eq_zero_or_eq_one (x i) with hx | hx <;> simp [hx]

theorem cut_sum (h : GramZero T) (u : κ → F2) : ∑ x ∈ cut T u, x = 0 := by
  funext j
  rw [Finset.sum_apply (M := fun _ => F2) j (cut T u) (fun x => x), cut, sum_filter]
  calc
    _ = ∑ x ∈ T, (u ⬝ᵥ x) * x j := by
      refine sum_congr rfl fun x _ => ?_
      rcases F2.eq_zero_or_eq_one (u ⬝ᵥ x) with hx | hx <;> simp [hx]
    _ = ∑ i, u i * ∑ x ∈ T, x i * x j := by
      simp only [dotProduct, sum_mul, mul_assoc, mul_sum]
      rw [sum_comm]
    _ = 0 := by simp [h _ j]

theorem even_of_sum (hs : ∑ x ∈ T, x = 0) (u : κ → F2) : 2 ∣ #(cut T u) := by
  rw [← ZMod.natCast_eq_zero_iff, cut, ← sum_boole]
  calc
    _ = ∑ x ∈ T, u ⬝ᵥ x := by
      refine sum_congr rfl fun x _ => ?_
      rcases F2.eq_zero_or_eq_one (u ⬝ᵥ x) with hx | hx <;> simp [hx]
    _ = 0 := by rw [← dotProduct_sum, hs, dotProduct_zero]

theorem even (h : GramZero T) (u : κ → F2) : 2 ∣ #(cut T u) := even_of_sum h.total u

/-- The weight modulo four is additive on self-orthogonal binary rows. -/
theorem mod_four (h : GramZero T) (u v : κ → F2) :
    #(cut T (u + v)) % 4 = (#(cut T u) + #(cut T v)) % 4 := by
  have he := even_of_sum (h.cut_sum u) v
  have ht : #(cut T (u + v)) + 2 * #(cut (cut T u) v) =
      #(cut T u) + #(cut T v) := by
    simp only [cut, filter_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [add_dotProduct]
    rcases F2.eq_zero_or_eq_one (u ⬝ᵥ x) with hu | hu <;>
      rcases F2.eq_zero_or_eq_one (v ⬝ᵥ x) with hv | hv <;>
        simp [hu, hv, F2.add_self]
  omega

omit [Fintype κ] in
theorem zero_or_three (h₀ : 0 ∉ T) (hs : ∑ x ∈ T, x = 0) : #T = 0 ∨ 3 ≤ #T := by
  classical
  by_contra! h
  rcases (show #T = 1 ∨ #T = 2 by omega) with h₁ | h₂
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h₁
    simp only [sum_singleton] at hs
    exact h₀ (by simp [hs])
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h₂
  rw [sum_pair hxy, F2.vec_add_eq_zero_iff] at hs
  exact hxy hs

theorem split_size (h : GramZero T) (h₀ : 0 ∉ T) (u : κ → F2) :
    (#(cut T u) = 0 ∨ 4 ≤ #(cut T u)) ∧ (#(cut T u) = #T ∨ #(cut T u) + 3 ≤ #T) := by
  classical
  have hs : cut T u ⊆ T := filter_subset _ _
  have hw : ∑ x ∈ T \ cut T u, x = 0 := by
    have := sum_sdiff (f := id) hs
    simpa only [id_eq, h.cut_sum, h.total, add_zero] using this
  have := zero_or_three (fun hx => h₀ (hs hx)) (h.cut_sum u)
  have := zero_or_three (fun hx => h₀ (sdiff_subset hx)) hw
  have := card_sdiff_add_card_eq_card hs
  have := h.even u
  omega

omit [Fintype κ] in
theorem small [Finite κ] (h : GramZero T) (h₀ : 0 ∉ T) : #T = 0 ∨ 7 ≤ #T := by
  let := Fintype.ofFinite κ
  classical
  by_contra! hn
  have ht := zero_or_three h₀ h.total
  have hx : 1 < #T := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hx
  have he (x y : κ → F2) (ha : x ∈ T) (hb : y ∈ T) (u : κ → F2) (hu : u ⬝ᵥ x = 1) :
      u ⬝ᵥ y = 1 := by
    have hp : 0 < #(cut T u) := card_pos.mpr ⟨x, mem_filter.mpr ⟨ha, hu⟩⟩
    have := h.split_size h₀ u
    have he : cut T u = T := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact (mem_filter.mp (show y ∈ cut T u from he.symm ▸ hb)).2
  apply hxy
  funext i
  have h₁ := he x y hx hy (Pi.single i 1)
  have h₂ := he y x hy hx (Pi.single i 1)
  simp only [single_dotProduct, one_mul] at h₁ h₂
  rcases F2.eq_zero_or_eq_one (x i) with ha | ha <;>
    rcases F2.eq_zero_or_eq_one (y i) with hb | hb <;> grind

variable [DecidableEq κ]

/-- The doubly-even row combinations. The row map need not be injective. -/
def four (T : Finset (κ → F2)) : Finset (κ → F2) :=
  univ.filter (fun u => 4 ∣ #(cut T u))

theorem zero_four (T : Finset (κ → F2)) : 0 ∈ four T := by
  exact mem_filter.mpr ⟨mem_univ _, by simp [cut]⟩

theorem four_add (h : GramZero T) {u v} (hu : u ∈ four T) (hv : v ∈ four T) :
    u + v ∈ four T := by
  simp only [four, mem_filter, mem_univ, true_and] at hu hv ⊢
  have := h.mod_four u v
  omega

/-- A nonzero column vanishing on the doubly-even subcode is unique. -/
theorem missing (h : GramZero T) {x : κ → F2} (hx : x ≠ 0)
    (hg : ∀ u ∈ four T, u ⬝ᵥ x ≠ 1) (v : κ → F2) :
    v ⬝ᵥ x = 0 ↔ v ∈ four T := by
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    let u : κ → F2 := Pi.single i 1
    have hu : u ⬝ᵥ x = 1 := by
      rw [single_dotProduct, one_mul]
      exact (F2.eq_zero_or_eq_one (x i)).resolve_left hi
    have h₁ : u ∉ four T := fun hm => hg u hm hu
    have h₂ : v + u ∉ four T := fun hm => hg _ hm (by rw [add_dotProduct, hv, zero_add, hu])
    simp only [four, mem_filter, mem_univ, true_and] at h₁ h₂ ⊢
    have := h.mod_four v u
    have := h.even v
    have := h.even u
    omega
  intro hv
  exact (F2.eq_zero_or_eq_one _).resolve_right (hg _ hv)

theorem at_most_one (h : GramZero T) (h₀ : 0 ∉ T) :
    #{x ∈ T | ¬ ∃ u ∈ four T, u ⬝ᵥ x = 1} ≤ 1 := by
  apply card_le_one.mpr
  simp only [mem_filter, not_exists, not_and]
  rintro x ⟨hx, hu⟩ y ⟨hy, hv⟩
  funext i
  have he := (h.missing (show x ≠ 0 by rintro rfl; exact h₀ hx) hu (Pi.single i 1)).trans
    (h.missing (show y ≠ 0 by rintro rfl; exact h₀ hy) hv (Pi.single i 1)).symm
  simp only [single_dotProduct, one_mul] at he
  rcases F2.eq_zero_or_eq_one (x i) with ha | ha <;>
    rcases F2.eq_zero_or_eq_one (y i) with hb | hb <;> grind

theorem seen_half (h : GramZero T) {x : κ → F2} (hx : ∃ u ∈ four T, u ⬝ᵥ x = 1) :
    2 * #{u ∈ four T | u ⬝ᵥ x = 1} = #(four T) := by
  obtain ⟨a, ha, hax⟩ := hx
  have he : #{u ∈ four T | u ⬝ᵥ x = 1} = #{u ∈ four T | ¬ u ⬝ᵥ x = 1} := by
    refine card_bij' (fun u _ => u + a) (fun u _ => u + a) ?_ ?_
      (fun u _ => vec_add_add_cancel u a) (fun u _ => vec_add_add_cancel u a)
    · intro u hu
      exact mem_filter.mpr ⟨h.four_add (mem_filter.mp hu).1 ha, by
        rw [add_dotProduct, (mem_filter.mp hu).2, hax, F2.add_self]
        exact zero_ne_one⟩
    intro u hu
    exact mem_filter.mpr ⟨h.four_add (mem_filter.mp hu).1 ha, by
      rw [add_dotProduct, (F2.eq_zero_or_eq_one _).resolve_right (mem_filter.mp hu).2,
        zero_add, hax]⟩
  have := card_filter_add_card_filter_not (s := four T) (fun u => u ⬝ᵥ x = 1)
  omega

/-- A projective self-orthogonal binary matrix has a doubly-even
word of weight at least half its length, rounded up. -/
theorem half (h : GramZero T) (h₀ : 0 ∉ T) {b : ℕ} (hb : 0 < b)
    (hu : ∀ u ∈ four T, #(cut T u) ≤ b) : #T ≤ 2 * b := by
  let A := T.filter (fun x => ∃ u ∈ four T, u ⬝ᵥ x = 1)
  have ha : #T ≤ #A + 1 := by
    have := card_filter_add_card_filter_not (s := T) (fun x => ∃ u ∈ four T, u ⬝ᵥ x = 1)
    have := h.at_most_one h₀
    unfold A
    omega
  have hu' : ∑ u ∈ four T, #(cut T u) < #(four T) * b := by
    have hh := sum_lt_sum hu ⟨0, zero_four T, by simpa [cut]⟩
    simpa using hh
  have hl : #A * #(four T) ≤ 2 * ∑ u ∈ four T, #(cut T u) := by
    calc
      _ = ∑ x ∈ A, #(four T) := by simp
      _ = ∑ x ∈ A, 2 * #{u ∈ four T | u ⬝ᵥ x = 1} :=
        sum_congr rfl fun x hx => (h.seen_half (mem_filter.mp hx).2).symm
      _ ≤ ∑ x ∈ T, 2 * #{u ∈ four T | u ⬝ᵥ x = 1} :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp only [cut, card_filter, ← mul_sum]; rw [sum_comm]
  have hw : #A * #(four T) < 2 * b * #(four T) := by
    rw [mul_assoc, mul_comm b]
    omega
  have := Nat.lt_of_mul_lt_mul_right hw
  omega

omit [Fintype κ] [DecidableEq κ] in
/-- The small-hole lemma used in Yu et al., arXiv:0901.1968,
Section IV, including both exceptional sizes 9 and 10. -/
theorem gap [Finite κ] (h : GramZero T) (h₀ : 0 ∉ T) :
    #T = 0 ∨ #T = 7 ∨ #T = 8 ∨ 11 ≤ #T := by
  classical
  let := Fintype.ofFinite κ
  have hs := h.small h₀
  by_contra! hn
  have hu : ∀ u ∈ four T, #(cut T u) ≤ 4 := by
    intro u hu
    have := (mem_filter.mp hu).2
    have := h.split_size h₀ u
    omega
  have := h.half h₀ (by decide) hu
  omega

end F2.WeightFloor.GramZero
