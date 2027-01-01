/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Census
import FTQCLean.Stabilizer.CheckCost.CornerParity.Triangles

/-!
# A cut with equal penalties for a missed or an extra edge

Usually the cut separates a single class `A` from its
complement. It can also split a class. Crossing edges score
one unit, the others minus one. A triangle contributes at most
one unit and a double at most minus one plus twice its number
of endpoints on the chosen side.
All weights are scaled by four to use the parity charge.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

/-- Weight four across a cut and minus four on each side. -/
def cutSign (A : Finset κ) (j k : κ) : ℤ := if j ∈ A ↔ k ∈ A then -4 else 4

omit [Fintype κ] in
theorem cutSign_comm (A : Finset κ) (j k : κ) : cutSign A j k = cutSign A k j := by
  by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;> simp [cutSign, *]

omit [Fintype κ] in
private theorem sign_tri (A : Finset κ) (j k l : κ) :
    cutSign A j k + cutSign A j l + cutSign A k l ≤ 4 := by
  by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;> by_cases hl : l ∈ A <;> simp [cutSign, *]

private theorem peak_sign (f : Frame g p A B C) :
    score g (cutSign A) p = 8 * ((#A : ℤ) * #B + #A * #C - #B * #C) := by
  have hab : rectangle (cutSign A) A B = (#A : ℤ) * #B * 4 := by
    apply rectangle_eq
    intro j hj k hk
    simp [cutSign, hj, disjoint_right.mp f.ab hk]
  have hac : rectangle (cutSign A) A C = (#A : ℤ) * #C * 4 := by
    apply rectangle_eq
    intro j hj k hk
    simp [cutSign, hj, disjoint_right.mp f.ac hk]
  have hbc : rectangle (cutSign A) B C = (#B : ℤ) * #C * -4 := by
    apply rectangle_eq
    intro j hj k hk
    simp [cutSign, disjoint_right.mp f.ab hj, disjoint_right.mp f.ac hk]
  rw [f.score_eq (cutSign_comm A), hab, hac, hbc]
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
    (∑ i ∈ D, score g (cutSign A) i) ≤ 16 * (#(D.biUnion (active g) ∩ A) : ℤ) - 8 * #D := by
  let v (j : κ) : ℤ := if j ∈ A then 1 else 0
  have hv : (∑ j ∈ D.biUnion (active g), v j) = (#(D.biUnion (active g) ∩ A) : ℤ) := by
    unfold v
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  rw [sum_biUnion h.endpoints] at hv
  have hh : (∑ i ∈ D, score g (cutSign A) i) ≤
      ∑ i ∈ D, (16 * ∑ j ∈ active g i, v j) - ∑ _ ∈ D, 8 := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨a, b, f⟩ := h.edge i hi
    obtain ⟨he, hn, _⟩ := f.ends
    rw [f.edge_score (cutSign_comm A), he, sum_pair hn]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [v, cutSign, *]
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hh
  omega

private theorem tri_sign (A : Finset κ) :
    (∑ i ∈ T, score g (cutSign A) i) ≤ 8 * (#T : ℤ) := by
  have he : (∑ i ∈ T, score g (cutSign A) i) ≤ ∑ _ ∈ T, 8 := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a, b, c, f⟩ := h.tri i hi
    rw [f.tri_score (cutSign_comm A)]
    have := sign_tri A a b c
    omega
  simpa [mul_comm] using he

/-- The cut can also split a class. A single edge receives credit
only for its endpoints on the chosen side, and each of the stars
in `V` crosses the cut twice on the same side of the count as the peak. -/
theorem unit_cut_on (X : Finset κ) {V : Finset ι}
    (hv : SimplePairs g (insert p V)) (hu : V ⊆ S)
    (hw : ∀ i ∈ V, score g (cutSign X) i = 16) :
    21 * score g (cutSign X) p + 336 * #D + 672 * #V ≤
      168 * ((Fintype.card ι : ℤ) + 2 * #(D.biUnion (active g) ∩ X) + #S) +
      2 * (∑ i ∈ univ.erase p, (penalty g i : ℤ)) ^ 2 +
      432 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hc (i) (hi : i ∈ S) : i ∈ insert p V ∨ i ∈ S \ V := by
    by_cases hm : i ∈ V
    · exact Or.inl (mem_insert_of_mem hm)
    exact Or.inr (mem_sdiff.mpr ⟨hi, hm⟩)
  have hp : p ∉ V := fun h' => h.peak.ne (h.star_load (hu h')).symm
  have hh := h.balance_on hv (mem_insert_self _ _) hc (cutSign X)
  have ha (j k : κ) : |cutSign X j k| = 4 := by unfold cutSign; split <;> decide
  have hs : (∑ i ∈ S \ V, score g (fun _ _ => 4) i) = (#(S \ V) : ℤ) * 16 := by
    have he (i) (hi : i ∈ S \ V) : score g (fun _ _ => 4) i = 16 := by
      obtain ⟨a, b, c, hn, r⟩ := h.star i (mem_sdiff.mp hi).1
      rw [r.star_score hn (fun _ _ => rfl)]
      decide
    exact (sum_congr rfl he).trans (by simp)
  have hr : (∑ i ∈ V, score g (cutSign X) i) = (#V : ℤ) * 16 :=
    (sum_congr rfl hw).trans (by simp)
  simp only [sum_insert hp, ha, hs, hr] at hh
  have he := h.exceptional (fun _ _ => 4) (fun _ _ => rfl) (fun _ _ => le_rfl)
  have hn := Int.ofNat_le.mpr h.count_le
  have hd := congrArg (fun x : ℕ => (x : ℤ)) (card_sdiff_add_card_eq_card hu)
  push_cast at hn hd
  linarith only [hh, he, hn, hd, h.edge_sign X, h.tri_sign X]

theorem endpoint_cut (f : Frame g p A B C) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    84 * (#A * #B + #A * #C) + 168 * #D ≤
      84 * (#B * #C + Fintype.card ι + 2 * #(D.biUnion (active g) ∩ A) + #S) +
        J ^ 2 + 216 * ∑ i ∈ E, siteLoad g i := by
  have hv : SimplePairs g (insert p ∅) := fun _ hi _ hr _ _ _ _ =>
    (mem_singleton.mp hi).trans (mem_singleton.mp hr).symm
  have hh := h.unit_cut_on A hv (empty_subset _) (by simp)
  rw [peak_sign f, card_empty] at hh
  dsimp only
  apply Int.ofNat_le.mp
  push_cast
  linarith only [hh]

/-- Unlike a triangle-neutral cut, this retains the actual
payload and constrains the size of a single class. -/
theorem unit_cut (f : Frame g p A B C) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    84 * (#A * #B + #A * #C) + 168 * #D ≤
      84 * (#B * #C + Fintype.card ι + 2 * #A + #S) + J ^ 2 + 216 * ∑ i ∈ E, siteLoad g i := by
  have := h.endpoint_cut f
  have : #(D.biUnion (active g) ∩ A) ≤ #A := card_le_card inter_subset_right
  omega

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

theorem cut_at_max {z : ℕ} (f : Frame g p A B C) (hu : z ≤ narrow g p) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    let l := siteLoad g p
    ∃ a, max #A (max #B #C) ≤ a ∧ a + 2 * z ≤ l ∧
      126 * a * l + 168 * #D ≤ 21 * (5 * a ^ 2 + l ^ 2) +
        84 * (Fintype.card ι + 2 * a + #S) + J ^ 2 + 216 * ∑ i ∈ E, siteLoad g i := by
  obtain ⟨X, Y, Z, g', hm, _, _⟩ := largest f le_rfl
  refine ⟨#X, hm, ?_, ?_⟩
  · have := hu.trans g'.rotate.min_le
    have := hu.trans g'.rotate.rotate.min_le
    rw [g'.load]
    omega
  have hh := h.unit_cut g'
  dsimp only at hh ⊢
  rw [g'.load]
  nlinarith only [hh, sq_nonneg ((#Y : ℤ) - #Z)]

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
  obtain ⟨a, ha, hl, he⟩ := h.cut_at_max f hu
  exact ⟨a, by omega, hl, he⟩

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
