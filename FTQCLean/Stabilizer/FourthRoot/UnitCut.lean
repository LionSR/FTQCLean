/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Census
import FTQCLean.Stabilizer.CornerParity.Triangles

/-!
# A cut with equal penalties for a missed or an extra edge

The two sides of the cut are a single class `A` and its
complement. Crossing edges score one unit, the others minus
one. A triangle contributes at most one unit and a double at
most minus one plus twice its number of endpoints in `A`.
All weights are scaled by four to use the parity charge.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

private def sign (A : Finset κ) (j k : κ) : ℤ := if j ∈ A ↔ k ∈ A then -4 else 4

omit [Fintype κ] in
private theorem sign_comm (A : Finset κ) (j k : κ) : sign A j k = sign A k j := by
  by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;> simp [sign, *]

omit [Fintype κ] in
private theorem sign_tri (A : Finset κ) (j k l : κ) :
    sign A j k + sign A j l + sign A k l ≤ 4 := by
  by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;> by_cases hl : l ∈ A <;> simp [sign, *]

private theorem peak_sign (f : Frame g p A B C) :
    score g (sign A) p = 8 * ((#A : ℤ) * #B + #A * #C - #B * #C) := by
  have hab : rectangle (sign A) A B = (#A : ℤ) * #B * 4 := by
    apply rectangle_eq
    intro j hj k hk
    simp [sign, hj, disjoint_right.mp f.ab hk]
  have hac : rectangle (sign A) A C = (#A : ℤ) * #C * 4 := by
    apply rectangle_eq
    intro j hj k hk
    simp [sign, hj, disjoint_right.mp f.ac hk]
  have hbc : rectangle (sign A) B C = (#B : ℤ) * #C * -4 := by
    apply rectangle_eq
    intro j hj k hk
    simp [sign, disjoint_right.mp f.ab hj, disjoint_right.mp f.ac hk]
  rw [f.score_eq (sign_comm A), hab, hac, hbc]
  ring

private theorem paired {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  nlinarith only [mul_nonneg (show 0 ≤ (b : ℤ) - a by omega) (show 0 ≤ (d : ℤ) - c by omega)]

private theorem largest {a : ℕ} (f : Frame g p A B C) (ha : a ≤ max #A (max #B #C)) :
    ∃ X Y Z, Frame g p X Y Z ∧ a ≤ #X ∧ #Y ≤ #X ∧ #Z ≤ #X := by
  rcases le_total #A #B with he | he
  · rcases le_total #B #C with hb | hb
    · exact ⟨_, _, _, f.rotate.rotate, by omega, by omega, hb⟩
    exact ⟨_, _, _, f.rotate, by omega, hb, he⟩
  rcases le_total #A #C with hb | hb
  · exact ⟨_, _, _, f.rotate.rotate, by omega, hb, by omega⟩
  exact ⟨_, _, _, f, by omega, he, hb⟩

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

theorem count_le : #D + #T + #S ≤ Fintype.card ι := by
  have ht : Disjoint D T := disjoint_left.mpr fun i hi hj => by
    have := h.edge_load hi
    have := h.tri_load hj
    omega
  have hs : Disjoint (D ∪ T) S := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rcases mem_union.mp hi with hd | hd
    · have := h.edge_load hd
      have := h.star_load hj
      omega
    obtain ⟨a, b, c, hn, f⟩ := h.star i hj
    have he := (f.leaves hn).1
    rw [h.tri_even hd] at he
    exact notMem_empty b (he.symm ▸ (mem_insert_self b {c}))
  rw [← card_union_of_disjoint ht, ← card_union_of_disjoint hs]
  exact card_le_univ _

private theorem edge_sign (A : Finset κ) :
    (∑ i ∈ D, score g (sign A) i) ≤ 16 * (#A : ℤ) - 8 * #D := by
  let v (j : κ) : ℤ := if j ∈ A then 1 else 0
  have hv : (∑ j ∈ D.biUnion (active g), v j) ≤ (#A : ℤ) := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
      intro j _ _
      unfold v
      split <;> decide))
    simp [v]
  rw [sum_biUnion h.endpoints] at hv
  have hh : (∑ i ∈ D, score g (sign A) i) ≤ ∑ i ∈ D, (16 * ∑ j ∈ active g i, v j) - ∑ _ ∈ D, 8 := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨a, b, f⟩ := h.edge i hi
    obtain ⟨he, hn, _⟩ := f.ends
    rw [f.edge_score (sign_comm A), he, sum_pair hn]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [v, sign, *]
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hh
  omega

private theorem tri_sign (A : Finset κ) :
    (∑ i ∈ T, score g (sign A) i) ≤ 8 * (#T : ℤ) := by
  have he : (∑ i ∈ T, score g (sign A) i) ≤ ∑ _ ∈ T, 8 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a, b, c, f⟩ := h.tri i hi
    rw [f.tri_score (sign_comm A)]
    have := sign_tri A a b c
    omega
  simpa [mul_comm] using he

/-- Unlike a triangle-neutral cut, this retains the actual
payload and constrains the size of a single class. -/
theorem unit_cut (f : Frame g p A B C) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    84 * (#A * #B + #A * #C) + 168 * #D ≤
      84 * (#B * #C + Fintype.card ι + 2 * #A + #S) + J ^ 2 + 216 * ∑ i ∈ E, siteLoad g i := by
  have hv : SimplePairs g {p} := fun _ hi _ hr _ _ _ _ =>
    (mem_singleton.mp hi).trans (mem_singleton.mp hr).symm
  have hh := h.balance_on hv (mem_singleton_self _) (fun _ hi => Or.inr hi) (sign A)
  have ha (j k : κ) : |sign A j k| = 4 := by unfold sign; split <;> decide
  have hs : (∑ i ∈ S, score g (fun _ _ => 4) i) = (#S : ℤ) * 16 := by
    have he (i) (hi : i ∈ S) : score g (fun _ _ => 4) i = 16 := by
      obtain ⟨a, b, c, hn, r⟩ := h.star i hi
      rw [r.star_score hn (fun _ _ => rfl)]
      decide
    exact (sum_congr rfl he).trans (by simp)
  simp only [sum_singleton, ha, hs, peak_sign f] at hh
  have he := h.exceptional (fun _ _ => 4) (fun _ _ => rfl) (fun _ _ => le_rfl)
  have hn := Int.ofNat_le.mpr h.count_le
  dsimp only
  apply Int.ofNat_le.mp
  push_cast at hn ⊢
  linarith only [hh, he, hn, h.edge_sign A, h.tri_sign A]

private theorem class_bound {a z : ℕ}
    (hf : ∃ A B C, Frame g p A B C ∧ a ≤ #A ∧ #B ≤ #A ∧ #C ≤ #A)
    (hz : 1 ≤ z) (hu : z ≤ narrow g p) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    168 * (a * z) + 168 * #D ≤
      84 * (z ^ 2 + Fintype.card ι + 2 * a + #S) + J ^ 2 +
        216 * ∑ i ∈ E, siteLoad g i := by
  intro J
  obtain ⟨A, B, C, f, ha, hb, hc⟩ := hf
  have hv := h.unit_cut f
  dsimp only at hv
  unfold J
  nlinarith only [hv, paired hb (hu.trans f.rotate.rotate.min_le),
    paired (hu.trans f.min_le) (hu.trans f.rotate.min_le),
    paired ha hz]

/-- Keep the full load in the cut. At fixed largest class
and total load, the other two classes have greatest product
when equal. This removes the dependence on a separate
estimate of the smallest class. -/
theorem largest_cut {z : ℕ} (hu : z ≤ narrow g p) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    let l := siteLoad g p
    ∃ a, widest g p ≤ 2 * a ∧ a + 2 * z ≤ l ∧
      126 * a * l + 168 * #D ≤ 21 * (5 * a ^ 2 + l ^ 2) +
        84 * (Fintype.card ι + 2 * a + #S) + J ^ 2 + 216 * ∑ i ∈ E, siteLoad g i := by
  obtain ⟨t, ht⟩ := widest_attained g p
  obtain ⟨A, B, C, f, hp⟩ := Frame.of_label g p t
  rw [hp, card_union_of_disjoint f.ab] at ht
  obtain ⟨X, Y, Z, g', hm, _, _⟩ := largest f le_rfl
  refine ⟨#X, by omega, ?_, ?_⟩
  · have := hu.trans g'.rotate.min_le
    have := hu.trans g'.rotate.rotate.min_le
    rw [g'.load]
    omega
  have hh := h.unit_cut g'
  dsimp only at hh ⊢
  rw [g'.load]
  nlinarith only [hh, sq_nonneg ((#Y : ℤ) - #Z)]

/-- If the full peak reaches `3a` and has an odd vertex,
one class has at least `a+1` members. The two remaining
classes can be bounded just by their common lower bound `z`. -/
theorem large_class {a z : ℕ} (hl : 3 * a ≤ siteLoad g p)
    (hn : 0 < #(oddRows g p)) (hz : 1 ≤ z) (hu : z ≤ narrow g p) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    168 * ((a + 1) * z) + 168 * #D ≤
      84 * (z ^ 2 + Fintype.card ι + 2 * (a + 1) + #S) + J ^ 2 +
        216 * ∑ i ∈ E, siteLoad g i := by
  apply h.class_bound _ hz hu
  rcases oddRows_eq g p with he | ⟨u, he⟩
  · rw [he.2.2, card_empty] at hn
    omega
  obtain ⟨A, B, C, f, ht⟩ := Frame.of_label g p u
  have hA := f.min_le
  have hB := f.rotate.min_le
  have hC := f.rotate.rotate.min_le
  have hh := f.imbalance (he.trans ht) (by omega) (by omega)
  rw [f.load] at hl
  exact largest f (by omega)

end SitePartition

end Symp.Checks.Corners
