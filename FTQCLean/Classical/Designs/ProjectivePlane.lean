/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.AffinePlane
import FTQCLean.Classical.Designs.SymmetricDesigns

/-!
# The projective plane `PG(2, q)`

Complete the affine plane `AG(2, q)` by one point at infinity per parallel class: a point `m` for
the lines of slope `m` and a point `∞` for the verticals, all on a new line at infinity. The points
are `F² ⊕ (F ∪ {∞})` and the lines are

* `{y = m x + c} ∪ {m}` (`ProjectivePlane.gline`), `{x = c} ∪ {∞}` (`ProjectivePlane.vline`), and
* the line at infinity `F ∪ {∞}` (`ProjectivePlane.linf`).

**Theorem** (`ProjectivePlane.isDesign`). This is a `2`-`(q² + q + 1, q + 1, 1)` design: every
pair of points is joined by a line (two affine points by their affine line, an affine point and a
point at infinity by the line through it in that direction, and two points at infinity by the line
at infinity), and there are only `q² + q + 1` lines (`Designs.isDesign_of_cover`).

**Corollaries.** There are exactly `q² + q + 1` lines (`ProjectivePlane.card_lines`), so the design
is symmetric, and **any two lines meet in exactly one point**
(`ProjectivePlane.card_inter_eq_one`, via `Designs.IsDesign.card_inter_of_symmetric`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 13, §2.
-/

open Finset

namespace ProjectivePlane

open AffinePlane

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The points of `PG(2, q)`: affine points and points at infinity (`none` is `∞`). -/
abbrev Pt := (F × F) ⊕ Option F

/-- The line `y = m x + c` completed by its point at infinity `m`. -/
def gline (m c : F) : Finset (Pt F) :=
  (graph F m c).map Function.Embedding.inl ∪ {Sum.inr (some m)}

/-- The line `x = c` completed by `∞`. -/
def vline (c : F) : Finset (Pt F) :=
  (vertical F c).map Function.Embedding.inl ∪ {Sum.inr none}

/-- The line at infinity. -/
def linf : Finset (Pt F) := univ.map Function.Embedding.inr

/-- The `q² + q + 1` lines of `PG(2, q)`. -/
def lines : Finset (Finset (Pt F)) :=
  (univ.image fun mc : F × F => gline F mc.1 mc.2) ∪ univ.image (vline F) ∪ {linf F}

variable {F}

theorem card_gline (m c : F) : #(gline F m c) = Fintype.card F + 1 := by
  rw [gline, card_union_of_disjoint (by simp), card_map, card_graph, card_singleton]

theorem card_vline (c : F) : #(vline F c) = Fintype.card F + 1 := by
  rw [vline, card_union_of_disjoint (by simp), card_map, card_vertical, card_singleton]

omit [Field F] [DecidableEq F] in
theorem card_linf : #(linf F) = Fintype.card F + 1 := by
  rw [linf, card_map, card_univ, Fintype.card_option]

theorem gline_mem (m c : F) : gline F m c ∈ lines F :=
  mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(m, c), mem_univ _, rfl⟩))

theorem vline_mem (c : F) : vline F c ∈ lines F :=
  mem_union_left _ (mem_union_right _ (mem_image.2 ⟨c, mem_univ _, rfl⟩))

theorem linf_mem : linf F ∈ lines F := mem_union_right _ (mem_singleton_self _)

/-- Two points lie on a common line. -/
theorem cover (P Q : Pt F) : ∃ b ∈ lines F, P ∈ b ∧ Q ∈ b := by
  have hsymm : ∀ P Q : Pt F, (∃ b ∈ lines F, P ∈ b ∧ Q ∈ b) → ∃ b ∈ lines F, Q ∈ b ∧ P ∈ b :=
    fun P Q ⟨b, hb, h1, h2⟩ => ⟨b, hb, h2, h1⟩
  rcases P with p | a <;> rcases Q with p' | a'
  · -- two affine points
    by_cases hpp : p = p'
    · subst hpp
      exact ⟨vline F p.1, vline_mem _, by simp [vline, mem_vertical],
        by simp [vline, mem_vertical]⟩
    have h := (isDesign (F := F)).count {p, p'} (card_pair hpp)
    obtain ⟨L, hL⟩ := card_pos.1 (by rw [h]; norm_num : 0 < #((AffinePlane.lines F).filter
      ({p, p'} ⊆ ·)))
    rw [mem_filter, insert_subset_iff, singleton_subset_iff] at hL
    obtain ⟨hL, h1, h2⟩ := hL
    simp only [AffinePlane.lines, mem_union, mem_image, mem_univ, true_and] at hL
    rcases hL with ⟨⟨m, c⟩, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨gline F m c, gline_mem m c, by simp [gline, h1], by simp [gline, h2]⟩
    · exact ⟨vline F c, vline_mem c, by simp [vline, h1], by simp [vline, h2]⟩
  · -- an affine point and a point at infinity
    rcases a' with _ | m
    · exact ⟨vline F p.1, vline_mem _, by simp [vline, mem_vertical], by simp [vline]⟩
    · exact ⟨gline F m (p.2 - m * p.1), gline_mem _ _, by simp [gline, mem_graph],
        by simp [gline]⟩
  · apply hsymm
    rcases a with _ | m
    · exact ⟨vline F p'.1, vline_mem _, by simp [vline, mem_vertical], by simp [vline]⟩
    · exact ⟨gline F m (p'.2 - m * p'.1), gline_mem _ _, by simp [gline, mem_graph],
        by simp [gline]⟩
  · exact ⟨linf F, linf_mem, by simp [linf], by simp [linf]⟩

omit [Field F] [DecidableEq F] in
theorem card_pt : Fintype.card (Pt F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

/-- **`PG(2, q)` is a `2`-`(q² + q + 1, q + 1, 1)` design.** -/
theorem isDesign : Designs.IsDesign 2 (Fintype.card F + 1) 1 (lines F) := by
  refine Designs.isDesign_of_cover (fun b hb => ?_) (fun T hT => ?_) ?_
  · simp only [lines, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hb
    rcases hb with (⟨mc, rfl⟩ | ⟨c, rfl⟩) | rfl
    · exact card_gline _ _
    · exact card_vline _
    · exact card_linf
  · obtain ⟨P, Q, -, rfl⟩ := card_eq_two.1 hT
    obtain ⟨b, hb, h1, h2⟩ := cover P Q
    exact ⟨b, hb, by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨h1, h2⟩⟩
  · rw [card_pt]
    set q := Fintype.card F
    have hB : #(lines F) ≤ q ^ 2 + q + 1 := by
      refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
        (add_le_add ?_ ?_)) (card_singleton _).le)
      · exact card_image_le.trans (by rw [card_univ, Fintype.card_prod, sq])
      · exact card_image_le.trans (by rw [card_univ])
    have hc : ∀ a : ℕ, a.choose 2 * 2 = a * (a - 1) := fun a => by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    have h1 := hc (q + 1)
    have h2 := hc (q ^ 2 + q + 1)
    rw [Nat.add_sub_cancel] at h1 h2
    have : #(lines F) * (q + 1).choose 2 * 2 ≤ (q ^ 2 + q + 1).choose 2 * 2 := by
      rw [mul_assoc, h1, h2]
      have : (q + 1) * q = q ^ 2 + q := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hB
    omega

/-- **`PG(2, q)` has `q² + q + 1` lines**, as many as points. -/
theorem card_lines : #(lines F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have h := (isDesign (F := F)).card_mul_choose
  rw [card_pt, one_mul] at h
  set q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  have hpos : 0 < (q + 1).choose 2 := Nat.choose_pos (by omega)
  refine Nat.eq_of_mul_eq_mul_right hpos (h.trans ?_)
  have hc : ∀ a : ℕ, a.choose 2 * 2 = a * (a - 1) := fun a => by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
  have h1 := hc (q + 1)
  have h2 := hc (q ^ 2 + q + 1)
  rw [Nat.add_sub_cancel] at h1 h2
  have : (q ^ 2 + q + 1).choose 2 * 2 = (q ^ 2 + q + 1) * (q + 1).choose 2 * 2 := by
    rw [h2, mul_assoc, h1]
    ring
  omega

/-- **Any two lines of `PG(2, q)` meet in exactly one point.** -/
theorem card_inter_eq_one {b b' : Finset (Pt F)} (hb : b ∈ lines F) (hb' : b' ∈ lines F)
    (hne : b ≠ b') : #(b ∩ b') = 1 := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  exact isDesign.card_inter_of_symmetric (by rw [card_lines, card_pt]) (by omega) (by omega)
    (by rw [card_pt]; omega) hb hb' hne

end ProjectivePlane
