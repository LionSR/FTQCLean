/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP
import FTQCLean.Classical.TensorCodes.ProductCodes

/-!
# Rigidity within one of the hypergraph product distance bound

Contract an X-cycle against a word of the first code. If the contraction
is nonzero, a cycle of weight at most `d + 1` has a full classical word
on an active row or has exactly one qubit in the other block. In the
second case the only obstruction to a straight word is a weight-two
check and a partition of a minimum word into two pieces, both with
the same unit syndrome. The converse constructs the cycle.

The contraction argument starts from the distance bound of Tillich and
Zémor, arXiv:0903.0566v2, Theorem 15. Compare also the
equality case at weight `d` for full-row-rank, full-support products in
arXiv:2609.01181, Proposition 11. The argument below treats one extra
qubit and allows arbitrary ranks and inactive coordinates.
-/

open Finset Matrix

namespace HGP

variable {R I S J : Type} {H : Matrix R I F2} {K : Matrix S J F2}
  {A : Matrix I J F2} {B : Matrix R S F2} {d : ℕ}

section Definitions

variable [Fintype I] [Fintype J] [DecidableEq S]

/-- A nonzero classical word on a row which supports a logical line. -/
def HasLine (H : Matrix R I F2) (K : Matrix S J F2) (A : Matrix I J F2) : Prop :=
  ∃ i u, H *ᵥ u = 0 ∧ u i ≠ 0 ∧ K *ᵥ A.row i = 0 ∧ A.row i ≠ 0

/-- The classical data of a single bend. The row of `H` joins two active
coordinates. The pieces in these rows add to a word of weight `d`. -/
structure Bend (H : Matrix R I F2) (K : Matrix S J F2) (d : ℕ) where
  a : I
  b : I
  r : R
  s : S
  x : J → F2
  y : J → F2
  ne : a ≠ b
  active : ∃ u, H *ᵥ u = 0 ∧ u a ≠ 0
  edge : ∀ i, H r i ≠ 0 ↔ i = a ∨ i = b
  leftCheck : K *ᵥ x = Pi.single s 1
  rightCheck : K *ᵥ y = Pi.single s 1
  apart : ∀ j, x j ≠ 0 → y j = 0
  weight : hammingNorm (x + y) = d

end Definitions

variable [Fintype I]

namespace Bend

variable [Fintype J] [DecidableEq S] (D : Bend H K d)

/-- The two segments of a bent word. -/
def segments [DecidableEq I] : Matrix I J F2 :=
  Matrix.of fun i j => if i = D.a then D.x j else if i = D.b then D.y j else 0

/-- The single qubit joining the two segments. -/
def joint [DecidableEq R] : Matrix R S F2 := Matrix.single D.r D.s 1

theorem check : K *ᵥ (D.x + D.y) = 0 := by
  rw [mulVec_add, D.leftCheck, D.rightCheck]
  exact funext fun _ => CharTwo.add_self_eq_zero _

theorem lengths : hammingNorm D.x + hammingNorm D.y = d := by
  have hz : (fun j => D.x j * D.y j) = 0 := by
    funext j
    by_cases h : D.x j = 0
    · simp [h]
    · simp [D.apart j h]
  simpa [hz, D.weight] using
    (hammingNorm_add_add_two_mul D.x D.y).symm

theorem two : hammingNorm (H.row D.r) = 2 := by
  classical
  have he : (univ.filter fun i => H.row D.r i ≠ 0) = {D.a, D.b} := by
    ext i
    simp [D.edge]
  rw [hammingNorm, he, card_pair D.ne]

end Bend

theorem exists_row_of_vecMul_ne_zero {u : I → F2} (h : u ᵥ* A ≠ 0) :
    ∃ i, u i ≠ 0 ∧ A.row i ≠ 0 := by
  contrapose! h
  funext j
  refine Finset.sum_eq_zero fun i _ => ?_
  change u i * A i j = 0
  rcases eq_or_ne (u i) 0 with hi | hi
  · rw [hi, zero_mul]
  · exact mul_eq_zero_of_right _ (congrFun (h i hi) j)

omit [Fintype I] in
private theorem row_joint [Fintype R] [DecidableEq R] [DecidableEq S] (r : R) (s : S) (i : I) :
    (Hᵀ * Matrix.single r s (1 : F2)).row i = Pi.single s (H r i) := by
  funext j
  rw [row_apply]
  rcases eq_or_ne j s with rfl | hj
  · rw [mul_single_apply_same, transpose_apply, mul_one, Pi.single_eq_same]
  · rw [mul_single_apply_of_ne _ _ _ _ _ hj, Pi.single_eq_of_ne hj]

omit [Fintype I] in
private theorem row_single_check [Fintype R] [Fintype J] [DecidableEq R] [DecidableEq S]
    {r : R} {s : S} (i : I)
    (h : A * Kᵀ = Hᵀ * Matrix.single r s (1 : F2)) :
    K *ᵥ A.row i = Pi.single s (H r i) := by
  rw [← vecMul_transpose, ← row_mul_eq_vecMul_row, h, row_joint]

private theorem second_endpoint {u : I → F2} (hu : H *ᵥ u = 0)
    {r : R} {a : I} (ha : H r a ≠ 0) (hua : u a ≠ 0) :
    ∃ b, b ≠ a ∧ H r b ≠ 0 := by
  by_contra! hn
  have h : ∑ i, H r i * u i = 0 := congrFun hu r
  rw [sum_eq_single a (fun b _ hb => by rw [hn b hb, zero_mul])
    (fun hb => absurd (mem_univ _) hb)] at h
  exact mul_ne_zero ha hua h

variable [Fintype J]

-- Equality in the projection bound makes every occupied column unique.
-- Two different rows with the same nonzero syndrome must exhaust all columns.
private theorem two_rows
    (hd : (d : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck K : Set (J → F2)))
    {u : I → F2} (hl : d ≤ hammingNorm (u ᵥ* A))
    (hs : hammingNorm (fun p : I × J => A p.1 p.2) ≤ d)
    {a b : I} (hab : a ≠ b) (ha : A.row a ≠ 0) (he : K *ᵥ A.row a = K *ᵥ A.row b) :
    (∀ j, A a j ≠ 0 → A b j = 0) ∧ hammingNorm (A.row a + A.row b) = d ∧
      ∀ i, A.row i ≠ 0 → i = a ∨ i = b := by
  classical
  let F := univ.filter fun p : I × J => A p.1 p.2 ≠ 0
  have hF : (F.image Prod.snd).card ≤ d := card_image_le.trans hs
  have hC : d ≤ (F.image Prod.snd).card := hl.trans (A.hammingNorm_vecMul_le_columns u)
  have hi : Set.InjOn Prod.snd (F : Set (I × J)) := card_image_iff.mp
    (card_image_le.antisymm (hs.trans hC))
  have unique {i i' j} (h : A i j ≠ 0) (h' : A i' j ≠ 0) : i = i' := by
    have h1 : (i, j) ∈ F := mem_filter.mpr ⟨mem_univ _, h⟩
    have h2 : (i', j) ∈ F := mem_filter.mpr ⟨mem_univ _, h'⟩
    exact congrArg Prod.fst (hi h1 h2 rfl)
  have apart : ∀ j, A a j ≠ 0 → A b j = 0 := fun _ h => of_not_not fun h' =>
    hab (unique h h')
  let w := A.row a + A.row b
  have hw : w ≠ 0 := by
    intro h
    apply ha
    funext j
    by_contra hn
    have h' : A a j + A b j = 0 := congrFun h j
    exact hn (by rw [apart j hn, add_zero] at h'; exact h')
  have hkw : K *ᵥ w = 0 := by
    unfold w
    rw [mulVec_add, he]
    exact funext fun _ => CharTwo.add_self_eq_zero _
  have hW : d ≤ hammingNorm w := (LinearCode.natCast_le_minDist_iff _).mp hd _
    (LinearCode.mem_ofCheck.mpr hkw) hw
  have hw' (j) (hj : w j ≠ 0) : A a j ≠ 0 ∨ A b j ≠ 0 := by
    by_contra! hn
    exact hj (by simp [w, hn])
  have he' : (univ.filter fun j => w j ≠ 0) = F.image Prod.snd := by
    refine eq_of_subset_of_card_le ?_ (hF.trans hW)
    intro j hj
    rcases hw' j (mem_filter.mp hj).2 with h | h
    · exact mem_image.mpr ⟨(a, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    · exact mem_image.mpr ⟨(b, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  refine ⟨apart, ?_, fun i hn => ?_⟩
  · exact le_antisymm ((congrArg Finset.card he').le.trans hF) hW
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hm : j ∈ F.image Prod.snd :=
      mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
    rw [← he'] at hm
    exact (hw' j (mem_filter.mp hm).2).imp (unique hj) (unique hj)

variable [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]

private theorem eq_single_of_light (hB : B ≠ 0)
    (hw : hammingNorm (fun p : R × S => B p.1 p.2) ≤ 1) :
    ∃ r s, B = Matrix.single r s 1 := by
  rcases eq_zero_or_exists_eq_single_of_hammingNorm_le_one hw with h | ⟨⟨r, s⟩, t, h⟩
  · exact absurd (Matrix.ext fun i j => congrFun h (i, j)) hB
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · rw [Pi.single_zero] at h
    exact absurd (Matrix.ext fun i j => congrFun h (i, j)) hB
  refine ⟨r, s, ?_⟩
  ext i j
  simpa [Pi.single_apply, single_apply, eq_comm (a := r), eq_comm (a := s)]
    using congrFun h (i, j)

/-- A short logical contraction contains an active line or is precisely a
bend, including its joint in the opposite block. -/
theorem line_or_bend [DecidableEq I]
    (hd : (d : ℕ∞) ≤ ClassicalCode.minDist (LinearCode.ofCheck K : Set (J → F2)))
    (hAB : A * Kᵀ = Hᵀ * B) {u : I → F2} (hu : H *ᵥ u = 0) (hn : u ᵥ* A ≠ 0)
    (hw : hammingNorm (hgpBlockWord A B) ≤ d + 1) :
    HasLine H K A ∨ ∃ D : Bend H K d, A = D.segments ∧ B = D.joint := by
  classical
  obtain ⟨a, hua, ha⟩ := exists_row_of_vecMul_ne_zero hn
  by_cases hk : K *ᵥ A.row a = 0
  · exact Or.inl ⟨a, u, hu, hua, hk, ha⟩
  right
  have hl := (LinearCode.natCast_le_minDist_iff _).mp hd _
    (LinearCode.mem_ofCheck.mpr (hgp_contraction_mulVec hAB hu)) hn
  have hA : d ≤ hammingNorm (fun p : I × J => A p.1 p.2) :=
    hl.trans ((A.hammingNorm_vecMul_le_columns u).trans card_image_le)
  rw [hgpBlockWord, F2.hammingNorm_sumElim] at hw
  have hB : B ≠ 0 := by
    intro hb
    apply hk
    rw [← vecMul_transpose, ← row_mul_eq_vecMul_row, hAB, hb, Matrix.mul_zero]
    rfl
  have hB' : 0 < hammingNorm (fun p : R × S => B p.1 p.2) :=
    hammingNorm_pos_iff.mpr fun h => hB (Matrix.ext fun i j => congrFun h (i, j))
  obtain ⟨r, s, rfl⟩ := eq_single_of_light hB (by omega)
  have hra : H r a ≠ 0 := by
    intro h
    exact hk (by rw [row_single_check a hAB, h, Pi.single_zero])
  obtain ⟨b, hba, hrb⟩ := second_endpoint hu hra hua
  have ha' : K *ᵥ A.row a = Pi.single s 1 := by
    rw [row_single_check a hAB, F2.eq_one_of_ne_zero hra]
  have hb' : K *ᵥ A.row b = Pi.single s 1 := by
    rw [row_single_check b hAB, F2.eq_one_of_ne_zero hrb]
  obtain ⟨hap, hwt, he⟩ := two_rows hd hl (by omega) hba.symm ha (ha'.trans hb'.symm)
  have hedge (i) : H r i ≠ 0 ↔ i = a ∨ i = b := by
    refine ⟨fun hi => he i fun h => ?_, ?_⟩
    · have hf := row_single_check i hAB
      rw [h, mulVec_zero] at hf
      exact hi (by simpa using (congrFun hf s).symm)
    · rintro (rfl | rfl)
      · exact hra
      · exact hrb
  refine ⟨⟨a, b, r, s, A.row a, A.row b, hba.symm, ⟨u, hu, hua⟩, hedge,
    ha', hb', hap, hwt⟩, ?_, rfl⟩
  ext i j
  by_cases hia : i = a
  · simp [Bend.segments, hia]
  by_cases hib : i = b
  · simp [Bend.segments, hib, hba]
  have hz : A.row i = 0 := of_not_not fun h => (he i h).elim hia hib
  simpa [Bend.segments, hia, hib] using congrFun hz j

namespace Bend

variable [DecidableEq I] (D : Bend H K d)

omit [Fintype R] [Fintype S] [DecidableEq R] in
theorem row (i) : D.segments.row i = if i = D.a then D.x else if i = D.b then D.y else 0 := by
  funext j
  simp [segments, apply_ite (fun v : J → F2 => v j)]

omit [Fintype R] [Fintype S] [DecidableEq R] in
theorem noLine : ¬ HasLine H K D.segments := by
  rintro ⟨i, _, _, _, hk, hn⟩
  rw [D.row] at hk hn
  by_cases ha : i = D.a
  · rw [ite_eq_left ha, D.leftCheck] at hk
    simpa using congrFun hk D.s
  by_cases hb : i = D.b
  · rw [ite_eq_right ha, ite_eq_left hb, D.rightCheck] at hk
    simpa using congrFun hk D.s
  · simp [ha, hb] at hn

omit [Fintype S] in
theorem cycle : D.segments * Kᵀ = Hᵀ * D.joint := by
  ext i j
  suffices (D.segments * Kᵀ).row i = (Hᵀ * D.joint).row i from congrFun this j
  rw [row_mul_eq_vecMul_row, vecMul_transpose, joint, row_joint, D.row]
  by_cases he : i = D.a ∨ i = D.b
  · rw [F2.eq_one_of_ne_zero ((D.edge _).mpr he)]
    rcases he with rfl | rfl
    · simp [D.leftCheck]
    · simp [D.ne.symm, D.rightCheck]
  · have h : H D.r i = 0 := of_not_not fun h => he ((D.edge i).mp h)
    push Not at he
    simp [h, he]

omit [Fintype R] [Fintype S] [DecidableEq R] in
theorem contraction : ∃ u, H *ᵥ u = 0 ∧ u ᵥ* D.segments ≠ 0 := by
  obtain ⟨u, hu, ha⟩ := D.active
  have hx : D.x ≠ 0 := by
    intro h
    have := D.leftCheck
    rw [h, mulVec_zero] at this
    simpa using congrFun this D.s
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  refine ⟨u, hu, fun h => ?_⟩
  have he : ∑ i, u i * D.segments i j = 0 := congrFun h j
  rw [sum_eq_single D.a] at he
  · exact mul_ne_zero ha hj (by simpa [segments] using he)
  · intro i _ hi
    simp [segments, hi, D.apart j hj]
  · simp

/-- Every admissible bend really is a nontrivial logical operator. -/
theorem logical [DecidableEq J] :
    hgpHZ H K *ᵥ hgpBlockWord D.segments D.joint = 0 ∧
      hgpBlockWord D.segments D.joint ∉ LinearCode.ofGenerator (hgpHX H K) :=
  ⟨(hgpHZ_mulVec_blockWord ..).mpr D.cycle,
    (hgpBlockWord_notMem_iff D.cycle).mpr (.inl D.contraction)⟩

theorem norm : hammingNorm (hgpBlockWord D.segments D.joint) = d + 1 := by
  have hj : (fun p : R × S => D.joint p.1 p.2) = Pi.single (D.r, D.s) (1 : F2) := by
    funext ⟨r, s⟩
    simp [joint, Pi.single_apply, single_apply, eq_comm (a := D.r), eq_comm (a := D.s)]
  rw [hgpBlockWord, F2.hammingNorm_sumElim, hj, hammingNorm_single _ one_ne_zero,
    LinearCode.hammingNorm_eq_sum_rows]
  change (∑ i, hammingNorm (D.segments.row i)) + 1 = _
  rw [← sum_subset (subset_univ {D.a, D.b}) (by
    intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [D.row, hi]), sum_pair D.ne, D.row, D.row]
  simpa [D.ne.symm] using D.lengths

end Bend

end HGP
