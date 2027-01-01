/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import FTQCLean.Classical.Designs.Combinatorial

/-!
# The affine plane `AG(2, q)` is a `2`-`(q², q, 1)` design

Over a finite field `F` with `q` elements, the lines of `F²` are the graphs
`y = m x + c` and the verticals `x = c` (`AffinePlane.lines`).

**Theorem** (`AffinePlane.isDesign`). Every line has `q` points and two distinct points lie on
exactly one line. Two points with the same abscissa lie on one vertical and on no graph; two points
with different abscissae lie on no vertical and on the graph of slope
`m = (y' - y) / (x' - x)` only.

**Corollary** (`AffinePlane.card_lines`). There are `q² + q` lines, from the block count
`b · C(q, 2) = C(q², 2)`. Each point lies on `q + 1` lines (`AffinePlane.card_lines_through`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §5.
-/

open Finset

namespace AffinePlane

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The graph `y = m x + c`. -/
def graph (m c : F) : Finset (F × F) := univ.filter fun p => p.2 = m * p.1 + c

/-- The vertical `x = c`. -/
def vertical (c : F) : Finset (F × F) := univ.filter fun p => p.1 = c

/-- The `q² + q` lines of `AG(2, q)`. -/
def lines : Finset (Finset (F × F)) :=
  (univ.image fun mc : F × F => graph F mc.1 mc.2) ∪ univ.image (vertical F)

variable {F}

theorem card_graph (m c : F) : #(graph F m c) = Fintype.card F := by
  rw [← card_univ (α := F)]
  refine card_nbij' (fun p => p.1) (fun x => (x, m * x + c)) (fun _ _ => by simp)
    (fun _ _ => by simp [graph]) (fun p hp => ?_) (fun _ _ => rfl)
  simp only [graph, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
  exact Prod.ext rfl hp.symm

omit [Field F] in
theorem card_vertical (c : F) : #(vertical F c) = Fintype.card F := by
  rw [← card_univ (α := F)]
  refine card_nbij' (fun p => p.2) (fun y => (c, y)) (fun _ _ => by simp)
    (fun _ _ => by simp [vertical]) (fun p hp => ?_) (fun _ _ => rfl)
  simp only [vertical, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
  exact Prod.ext hp.symm rfl

theorem mem_graph {m c : F} {p : F × F} : p ∈ graph F m c ↔ p.2 = m * p.1 + c := by
  simp [graph]

omit [Field F] in
theorem mem_vertical {c : F} {p : F × F} : p ∈ vertical F c ↔ p.1 = c := by
  simp [vertical]

/-- **The affine plane `AG(2, q)` is a `2`-`(q², q, 1)` design.** -/
theorem isDesign : Designs.IsDesign 2 (Fintype.card F) 1 (lines F) := by
  refine ⟨fun b hb => ?_, fun T hT => ?_⟩
  · simp only [lines, mem_union, mem_image, mem_univ, true_and] at hb
    rcases hb with ⟨mc, rfl⟩ | ⟨c, rfl⟩
    · exact card_graph _ _
    · exact card_vertical _
  obtain ⟨p, p', hpp, rfl⟩ := card_eq_two.1 hT
  rw [card_eq_one]
  by_cases hx : p.1 = p'.1
  · -- the vertical through both points
    refine ⟨vertical F p.1, ?_⟩
    ext b
    simp only [mem_filter, lines, mem_union, mem_image, mem_univ, true_and, mem_singleton,
      insert_subset_iff, singleton_subset_iff]
    constructor
    · rintro ⟨⟨mc, rfl⟩ | ⟨c, rfl⟩, h1, h2⟩
      · rw [mem_graph] at h1 h2
        exact absurd (Prod.ext hx (by rw [h1, h2, hx])) hpp
      · rw [mem_vertical] at h1
        rw [h1]
    · rintro rfl
      exact ⟨Or.inr ⟨p.1, rfl⟩, mem_vertical.2 rfl, mem_vertical.2 hx.symm⟩
  · -- the graph through both points
    have hd : p'.1 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    set m := (p'.2 - p.2) / (p'.1 - p.1) with hm
    refine ⟨graph F m (p.2 - m * p.1), ?_⟩
    ext b
    simp only [mem_filter, lines, mem_union, mem_image, mem_univ, true_and, mem_singleton,
      insert_subset_iff, singleton_subset_iff]
    constructor
    · rintro ⟨⟨⟨m', c'⟩, rfl⟩ | ⟨c, rfl⟩, h1, h2⟩
      · rw [mem_graph] at h1 h2
        have hm' : m' = m := by
          rw [hm, eq_div_iff hd]
          dsimp only at h1 h2
          rw [h1, h2]
          ring
        have hc' : c' = p.2 - m * p.1 := by
          dsimp only at h1
          rw [h1, hm']
          ring
        dsimp only
        rw [hm', hc']
      · rw [mem_vertical] at h1 h2
        exact absurd (h1.trans h2.symm) hx
    · rintro rfl
      refine ⟨Or.inl ⟨(m, p.2 - m * p.1), rfl⟩, mem_graph.2 (by ring), mem_graph.2 ?_⟩
      rw [hm]
      field_simp
      ring

/-- **`AG(2, q)` has `q² + q` lines.** -/
theorem card_lines (hq : 2 ≤ Fintype.card F) :
    #(lines F) = Fintype.card F ^ 2 + Fintype.card F := by
  have h := (isDesign (F := F)).card_mul_choose
  rw [Fintype.card_prod, one_mul, Nat.choose_two_right, Nat.choose_two_right] at h
  set q := Fintype.card F
  have h2 : 0 < q * (q - 1) / 2 := Nat.div_pos (by nlinarith [Nat.sub_add_cancel (by omega :
    1 ≤ q)]) (by norm_num)
  have hq2 : q * q * (q * q - 1) / 2 = (q ^ 2 + q) * (q * (q - 1) / 2) := by
    have heven : 2 ∣ q * (q - 1) := (Nat.even_mul_pred_self q).two_dvd
    obtain ⟨t, ht⟩ := heven
    rw [ht, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    have : q * q * (q * q - 1) = 2 * ((q ^ 2 + q) * t) := by
      have hq1 : 1 ≤ q := by omega
      have e1 : q * q - 1 = (q - 1) * (q + 1) := by
        zify [hq1, Nat.one_le_iff_ne_zero.2 (by positivity : q * q ≠ 0)]
        ring
      rw [e1]
      calc q * q * ((q - 1) * (q + 1)) = (q * (q - 1)) * (q * (q + 1)) := by ring
        _ = 2 * ((q ^ 2 + q) * t) := by rw [ht]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hq2] at h
  exact Nat.eq_of_mul_eq_mul_right h2 h

/-- **Each point of `AG(2, q)` lies on `q + 1` lines.** -/
theorem card_lines_through (hq : 2 ≤ Fintype.card F) (p : F × F) :
    #((lines F).filter (p ∈ ·)) = Fintype.card F + 1 := by
  have h := (isDesign (F := F)).rep_mul p
  rw [Fintype.card_prod, one_mul] at h
  set q := Fintype.card F
  have hq1 : 0 < q - 1 := by omega
  refine Nat.eq_of_mul_eq_mul_right hq1 (h.trans ?_)
  have hq0 : 1 ≤ q := by omega
  zify [hq0, Nat.one_le_iff_ne_zero.2 (by positivity : q * q ≠ 0)]
  ring

end AffinePlane
