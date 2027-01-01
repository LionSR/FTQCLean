/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TripartiteSite

/-!
# From two pair decompositions to commuting checks

Put a site on each of a collection of complete tripartite graphs
on the row labels, and one site on each triangle of an edge
decomposition of their union. Each family covers a pair at most
once. This gives both commutation and separation.
-/

open Finset Function

namespace Symp.Checks.Classes

variable {ι ρ V : Type*} [DecidableEq V]

/-- No pair of distinct active rows occurs twice within this family. -/
def Linear (H : ι → Classes V) : Prop :=
  ∀ i j x y, x ≠ y → x ∈ (H i).active → y ∈ (H i).active →
    x ∈ (H j).active → y ∈ (H j).active → i = j

/-- Two simple decompositions of the same set of edges.
The smaller blocks have one vertex in each class. -/
structure Resolution (H : ι → Classes V) (T : ρ → Classes V) (a b c : ℕ) : Prop where
  large : ∀ i, #(H i).a = a ∧ #(H i).b = b ∧ #(H i).c = c
  small : ∀ j, #(T j).a = 1 ∧ #(T j).b = 1 ∧ #(T j).c = 1
  left : Linear H
  right : Linear T
  edges : ∀ x y, (∃ i, (H i).adj x y ≠ 0) ↔ ∃ j, (T j).adj x y ≠ 0

variable {H : ι → Classes V} {T : ρ → Classes V} {a b c : ℕ}

theorem mask_big (P : Classes V) (t : Fin 3) : 2 ≤ #(P.mask t) :=
  P.mask_size (card_pos.mpr P.ha) (card_pos.mpr P.hb) (card_pos.mpr P.hc) t

theorem Linear.inj (h : Linear H) {i j : ι} {s t : Fin 3}
    (he : (H i).mask s = (H j).mask t) : i = j ∧ s = t := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp ((H i).mask_big s)
  have hij := h i j x y hne ((H i).mask_subset s hx) ((H i).mask_subset s hy)
    ((H j).mask_subset t (he ▸ hx)) ((H j).mask_subset t (he ▸ hy))
  subst j
  exact ⟨rfl, (H i).mask_inj he⟩

def lines (H : ι → Classes V) (j : V) : Symp ι F2 :=
  Symp.mk (fun i => (H i).X j) (fun i => (H i).Z j)


theorem line_labels [Fintype V] (H : ι → Classes V) (i : ι) (t : Fin 3) :
    labels (lines H) (i, t) = (H i).mask t := by
  ext j
  simp only [labels, mem_filter, mem_univ, true_and, ← triple_mask]
  fin_cases t <;> rfl

theorem Linear.separate [Finite V] (h : Linear H) : Separate (lines H) := by
  let : Fintype V := Fintype.ofFinite V
  constructor
  · rintro ⟨i, t⟩ he
    have hh := (H i).mask_big t
    rw [← line_labels] at hh
    change 2 ≤ hammingNorm (columns (lines H) (i, t)) at hh
    rw [he, hammingNorm_zero] at hh
    omega
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  have hm : (H i).mask s = (H j).mask t := by
    rw [← line_labels, ← line_labels, labels, labels, he]
  exact Prod.ext (h.inj hm).1 (h.inj hm).2

/-- Combining the two families on the same rows. -/
def resolved (H : ι → Classes V) (T : ρ → Classes V) (j : V) : Symp (ι ⊕ ρ) F2 :=
  sumElim (lines H j) (lines T j)

theorem Resolution.separate [Finite V] (h : Resolution H T a b c) (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Separate (resolved H T) := by
  let : Fintype V := Fintype.ofFinite V
  refine h.left.separate.join h.right.separate ?_
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  rw [line_labels, line_labels] at he
  obtain ⟨h₁, h₂, h₃⟩ := h.large i
  have hh := (H i).mask_size (ha.trans_eq h₁.symm) (hb.trans_eq h₂.symm)
    (hc.trans_eq h₃.symm) s
  have ht := card_le_card ((T j).mask_subset t)
  rw [he] at hh
  obtain ⟨hx, hy, hz⟩ := h.small j
  rw [active_card, hx, hy, hz] at ht
  omega

variable [Fintype ι] [Fintype ρ]

theorem Linear.once (h : Linear H) (x y : V) :
    ∃ k : ℕ, (∑ i, (H i).adj x y) = (k : F2) ∧
      (∑ i, (if (H i).adj x y ≠ 0 then 1 else 0 : ℕ)) = k ∧
      ((∃ i, (H i).adj x y ≠ 0) ∧ k = 1 ∨ (¬∃ i, (H i).adj x y ≠ 0) ∧ k = 0) := by
  classical
  by_cases ht : ∃ i, (H i).adj x y ≠ 0
  · obtain ⟨i, hi⟩ := ht
    have he (j : ι) (hj : j ≠ i) : (H j).adj x y = 0 := by
      by_contra hh
      obtain ⟨hx, hy, hn⟩ := (H j).inside hh
      exact hj (h _ _ x y hn hx hy ((H i).inside hi).1 ((H i).inside hi).2.1)
    refine ⟨1, ?_, ?_, Or.inl ⟨⟨i, hi⟩, rfl⟩⟩
    · rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj => he j hj, Nat.cast_one]
      exact (F2.eq_zero_or_eq_one _).resolve_left hi
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [he j hj]), ite_eq_left hi]
  refine ⟨0, ?_, ?_, Or.inr ⟨ht, rfl⟩⟩
  · push Not at ht
    simp [ht]
  push Not at ht
  simp [ht]

theorem Resolution.same (h : Resolution H T a b c) (x y : V) :
    (∑ i, (H i).adj x y) = ∑ j, (T j).adj x y ∧
    (∑ i, (if (H i).adj x y ≠ 0 then 1 else 0 : ℕ)) =
      ∑ j, (if (T j).adj x y ≠ 0 then 1 else 0 : ℕ) := by
  obtain ⟨l, h₁, h₂, hl⟩ := h.left.once x y
  obtain ⟨r, h₃, h₄, hr⟩ := h.right.once x y
  rw [h.edges] at hl
  have hh : l = r := by grind
  rw [h₁, h₂, h₃, h₄, hh]
  exact ⟨rfl, rfl⟩

theorem line_form (H : ι → Classes V) (x y : V) :
    form (lines H x) (lines H y) = ∑ i, (H i).adj x y := by
  rw [form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  rfl

/-- Commutation follows by matching each local contribution
with one in the other family. -/
theorem Resolution.orthogonal (h : Resolution H T a b c) (x y : V) :
    form (resolved H T x) (resolved H T y) = 0 := by
  rw [resolved, resolved, form_sumElim, line_form, line_form, (h.same x y).1, F2.add_self]

/-- Counting the same edges over the natural numbers gives the
exact number of three-interaction sites. -/
theorem Resolution.card [Finite V] (h : Resolution H T a b c) :
    3 * Fintype.card ρ = (a * b + a * c + b * c) * Fintype.card ι := by
  let : Fintype V := Fintype.ofFinite V
  have ht (x : V) : (∑ y, ∑ i, (if (H i).adj x y ≠ 0 then 1 else 0 : ℕ)) =
      ∑ j, ∑ y, (if (T j).adj x y ≠ 0 then 1 else 0 : ℕ) := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => (h.same _ _).2
  have he := sum_congr (s₁ := univ) rfl fun x _ => ht x
  conv_lhs at he =>
    arg 2; ext x; rw [sum_comm]
  conv_lhs at he => rw [sum_comm]
  conv_rhs at he => rw [sum_comm]
  simp only [count, (h.large _).1, (h.large _).2.1, (h.large _).2.2,
    (h.small _).1, (h.small _).2.1, (h.small _).2.2, sum_const,
    card_univ, smul_eq_mul] at he
  linarith

variable [Fintype V] [DecidableEq ι] [DecidableEq ρ]

theorem load (H : ι → Classes V) (i : ι) : siteLoad (lines H) i = #(H i).active := by
  rw [siteLoad]
  congr 1
  ext j
  simp [lines, mem_support, X, Z, active]
  tauto

/-- The large sites pay their actual class sum and the triangle
sites cost three apiece. Both have non-singleton columns. -/
theorem Resolution.tile (h : Resolution H T a b c) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    Tile (resolved H T) 2 (a + b + c)
      ((a + b + c) * Fintype.card ι + 3 * Fintype.card ρ) := by
  have hl (i : ι) : siteLoad (resolved H T) (.inl i) = a + b + c := by
    have hh : siteLoad (resolved H T) (.inl i) = siteLoad (lines H) i := by
      simp only [siteLoad, mem_support]
      rfl
    rw [hh, load, active_card, (h.large i).1, (h.large i).2.1, (h.large i).2.2]
  have hr (i : ρ) : siteLoad (resolved H T) (.inr i) = 3 := by
    have hh : siteLoad (resolved H T) (.inr i) = siteLoad (lines T) i := by
      simp only [siteLoad, mem_support]
      rfl
    rw [hh, load, active_card, (h.small i).1, (h.small i).2.1, (h.small i).2.2]
  refine ⟨h.separate ha hb hc, h.orthogonal, ?_, ?_, ?_⟩
  · rintro ⟨i | i, t⟩
    · have he : labels (resolved H T) (.inl i, t) = labels (lines H) (i, t) := by
        fin_cases t <;> rfl
      rw [he, line_labels]
      exact (H i).mask_big t
    have he : labels (resolved H T) (.inr i, t) = labels (lines T) (i, t) := by
      fin_cases t <;> rfl
    rw [he, line_labels]
    exact (T i).mask_big t
  · rintro (i | i)
    · exact (hl _).le
    rw [hr]
    omega
  rw [← sum_siteLoad, Fintype.sum_sum_type]
  simp only [hl, hr, sum_const, card_univ, smul_eq_mul, mul_comm]
  exact le_rfl

end Symp.Checks.Classes
