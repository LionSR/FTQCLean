/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Orthogonal
import FTQCLean.Stabilizer.LDPC.LocalCount

/-!
# Splitting off the short syndrome directions

Choose a basis of the local short directions and pair it with its orthogonal
complement at every site. A one-dimensional local space is its own orthogonal
complement. After eliminating the stabilizer intersections on both sides, the
first side obeys the Moore bound. The second gives a classical distance problem
with a controlled number of remaining checks.
-/

open Finset Submodule

namespace CheckWeight.Frame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {g : κ → Symp ι F2} {G : Finset ι}

/-- A pair of frames is orthogonal if at every shared site the two local lists
consist of the same single nonzero axis. -/
theorem orthogonal {E F : Frame ι}
    (h : ∀ i, ∀ a ∈ E.labels i, ∀ b ∈ F.labels i, a = b) :
    E.space ≤ Symp.dual F.space := by
  refine span_le.2 ?_
  rintro _ ⟨⟨i, a⟩, hi, rfl⟩
  apply Symp.mem_dual_span.2
  rintro _ ⟨⟨j, b⟩, hj, rfl⟩
  by_cases he : i = j
  · subst j
    rw [h i a (E.mem_points.1 hi) b (F.mem_points.1 hj), Symp.form_self]
  by_contra hn
  have h' := ((form_atSite_ne (E.ne (E.mem_points.1 hi)) _ i).1 hn).1
  exact h' (letter_atSite_of_ne he _)

private theorem local_complement (s : Finset Letter) (hs : s ⊆ axes) (hc : s.card ≤ 2) :
    ∃ t : Finset Letter, t ⊆ axes ∧ s.card + t.card = 2 ∧ ∀ a ∈ s, ∀ b ∈ t, a = b := by
  by_cases h : s.card = 0
  · obtain ⟨u, hu, hu'⟩ := exists_subset_card_eq (show 2 ≤ axes.card by decide)
    exact ⟨u, hu, by omega, by simp [card_eq_zero.1 h]⟩
  by_cases h' : s.card = 1
  · exact ⟨s, hs, by omega, fun _ ha _ hb => card_le_one_iff.1 h'.le ha hb⟩
  exact ⟨∅, empty_subset _, by rw [card_empty]; omega, by simp⟩

/-- Choose orthogonal frames of combined dimension twice the number of sites.
The first frame contains a maximal independent set of short directions. -/
theorem split [Fintype κ] (g : κ → Symp ι F2) (G : Finset ι) :
    ∃ E F : Frame ι, (∀ i, i ∉ G → E.labels i = ∅) ∧ (∀ i, i ∉ G → F.labels i = ∅) ∧
      (∀ i, E.labels i ⊆ sparseAxes g i) ∧ E.space ≤ Symp.dual F.space ∧
      E.points.card = ∑ i ∈ G, width g i ∧ E.points.card + F.points.card = 2 * G.card := by
  choose s hs hcard using fun i =>
    exists_subset_card_eq (show width g i ≤ (sparseAxes g i).card from min_le_right _ _)
  have hv (i : ι) : s i ⊆ axes := (hs i).trans (filter_subset _ _)
  have hc (i : ι) : (s i).card ≤ 2 := (hcard i).le.trans (min_le_left _ _)
  choose t ht hsum hp using fun i => local_complement (s i) (hv i) (hc i)
  let E : Frame ι :=
    { labels := fun i => if i ∈ G then s i else ∅
      valid := fun i => by split <;> first | exact hv _ | exact empty_subset _
      cap := fun i => by split <;> first | exact hc _ | simp }
  let F : Frame ι :=
    { labels := fun i => if i ∈ G then t i else ∅
      valid := fun i => by split <;> first | exact ht _ | exact empty_subset _
      cap := fun i => by have := hsum i; split <;> simp; omega }
  refine ⟨E, F, fun i hi => by simp [E, hi], fun i hi => by simp [F, hi], ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ G <;> simp [E, hi, hs]
  · apply orthogonal
    intro i
    by_cases hi : i ∈ G
    · simpa [E, F, hi] using hp i
    · simp [E, hi]
  · rw [points_card]
    have h : ∑ i ∈ G, width g i = ∑ i, if i ∈ G then width g i else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ G <;> simp [E, hi, hcard]
  · rw [points_card, points_card, ← sum_add_distrib]
    calc
      _ = ∑ i, if i ∈ G then 2 else 0 := by
        exact sum_congr rfl fun i _ => by by_cases hi : i ∈ G <;> simp [E, F, hi, hsum]
      _ = _ := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_comm]

variable [Fintype κ] {q m l : ℕ}

/-- A residual classical problem with a large number of coordinates relative to
the number of rows it inherits. The two inequalities use a common row count. -/
theorem residual (hd : Protected g G l) (hl : 2 * m + 1 ≤ l)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m) :
    ∃ (D : Frame ι) (J : Finset κ), D.Clear (rows g J) l ∧
      q * ((∑ i ∈ G, width g i) + J.card) ≤
        2 * q * Fintype.card κ + (Fintype.card κ + q + 1) ∧
      q * (2 * G.card + J.card) ≤ q * (D.points.card + 2 * Fintype.card κ) +
        (Fintype.card κ + q + 1) := by
  obtain ⟨E, F, he, hf, hsub, horth, hw, heq⟩ := split g G
  obtain ⟨A⟩ := compress E g
  obtain ⟨B⟩ := compress F g
  have hA := A.clear he hd
  have hc : q * A.D.points.card ≤ (q + 1) * (A.J.card + 1) := by
    rw [← Fintype.card_coe (s := A.J)]
    refine A.D.sparse (m := m) (g := rows g A.J) ?_ ?_ ?_
    · intro i a ha
      exact (column_rows_le A.J _ _).trans ((mem_sparseAxes _).1 (hsub i (A.subset _ ha))).2
    · exact fun v hv hv' => hA v hv (hv'.trans hl)
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ _) _)) hm
  have h₁ := Nat.mul_le_mul_left q (A.cross B horth)
  have h₂ := Nat.mul_le_mul_left q (B.cross A
    (show F.space ≤ Symp.dual E.space from
      fun _ hy => Symp.mem_dual.2 fun _ hx => Symp.mem_dual'.1 (horth hx) _ hy))
  have hJ := card_le_univ A.J
  refine ⟨B.D, B.J, B.clear hf hd, ?_, ?_⟩
  · rw [← hw]
    linarith only [h₁, hc, hJ, Nat.mul_le_mul_left q hJ]
  · rw [← heq]
    linarith only [h₁, h₂, hc, hJ]

end CheckWeight.Frame
