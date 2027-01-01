/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Assembly

/-!
# Large and disjoint sets of error labels

The large sites have either two or three active classes.
Their first two classes already suffice to distinguish the
three labels at one site. Expanding their signs gives one
term for every crossing of two different classes.
-/

open Finset Function

namespace Symp.Checks.PairedLatin.Piece

variable {V : Type*} [DecidableEq V]

theorem cuts_large {p : Piece V} (ha : 4 ≤ #p.a) (hb : 4 ≤ #p.b) (t : Fin 3) :
    4 ≤ #(p.cuts t) := by
  fin_cases t
  · exact ha.trans (card_le_card (subset_union_left (s₂ := p.c)))
  · exact hb.trans (card_le_card (subset_union_left (s₂ := p.c)))
  exact ha.trans (card_le_card (subset_union_left (s₂ := p.b)))

theorem cut_meets {p : Piece V} (ha : 4 ≤ #p.a) (hb : 4 ≤ #p.b) (t : Fin 3) :
    ∃ j ∈ p.cuts t, j ∈ p.a ∪ p.b := by
  obtain ⟨x, hx⟩ := card_pos.mp ((show 0 < 4 by decide).trans_le ha)
  obtain ⟨y, hy⟩ := card_pos.mp ((show 0 < 4 by decide).trans_le hb)
  fin_cases t
  · exact ⟨x, mem_union_left _ hx, mem_union_left _ hx⟩
  · exact ⟨y, mem_union_left _ hy, mem_union_right _ hy⟩
  exact ⟨x, mem_union_left _ hx, mem_union_left _ hx⟩

theorem cuts_unique {p : Piece V} (h : p.Valid) (ha : 4 ≤ #p.a) (hb : 4 ≤ #p.b) :
    Injective p.cuts := by
  obtain ⟨x, hx⟩ := card_pos.mp ((show 0 < 4 by decide).trans_le ha)
  obtain ⟨y, hy⟩ := card_pos.mp ((show 0 < 4 by decide).trans_le hb)
  have hxb := disjoint_left.mp h.1 hx
  have hya := disjoint_left.mp h.1.symm hy
  have hxc := disjoint_left.mp h.2.1 hx
  have hyc := disjoint_left.mp h.2.2 hy
  intro i j he
  have h₁ := congrArg (x ∈ ·) he
  have h₂ := congrArg (y ∈ ·) he
  fin_cases i <;> fin_cases j <;> first | rfl |
    simp [cuts, hx, hy, hxb, hya, hxc, hyc] at h₁ h₂

theorem cut_inside (p : Piece V) (t : Fin 3) : p.cuts t ⊆ p.a ∪ p.b ∪ p.c := by
  fin_cases t <;> intro j hj <;> simp [cuts] at hj ⊢ <;> tauto

theorem bit_sum (s : Finset V) (j : V) : ∑ a ∈ s, F2.indicator {a} j = F2.indicator s j := by
  simp [F2.indicator]

theorem wedge_sum (s t : Finset V) (j k : V) :
    wedge s t j k = ∑ a ∈ s, ∑ b ∈ t, edgeSign j k (a, b) := by
  simp only [wedge, edgeSign, sum_add_distrib, ← mul_sum, bit_sum, ← sum_mul]

theorem wedge_map {A B : Type*} (s : Finset A) (t : Finset B)
    (a : A ↪ V) (b : B ↪ V) (j k : V) :
    wedge (s.map a) (t.map b) j k =
      ∑ x ∈ s, ∑ y ∈ t, edgeSign j k (a x, b y) := by
  simp only [wedge_sum, sum_map]

end Symp.Checks.PairedLatin.Piece
