/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.ColumnTests

/-!
# Rigidity of the split-count bound

At odd distance at least five, equality for every critical marked set
is equivalent to at most two checks incident on each site. The forward
direction extends the linear tests from the critical layer to a set
missing only the anchor and one other site. The reverse direction uses
the transpose check matrix to realize each test on the marked sites.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}
  {C : Finset (Fin (m + 1))} {a : Fin (m + 1)}
  {X : Matrix (Fin (m + 1)) (Fin m) F2} {D : Finset (Fin (m + 1))}

theorem testable_of_min (k : RepBasis K) (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hmin : (splitMasks K (m + 1) t).card = m * (m + 1).choose t)
    (hx : K * X = 1) (hx' : ∀ s, X a s = 0) (ha : a ∉ D) (hd : t - 1 ≤ D.card) :
    Testable X D := by
  refine testable_of_card_subsets (by omega) ?_ ha hd
  intro B hb hB
  have hh : (insert a B).card = t := by rw [card_insert_of_notMem hb, hB]; omega
  have he := (k.split_min_iff hm).mp hmin _ hh
  rw [splits, k.split_fiber_eq (mem_insert_self a B) hh hm hx hx', erase_insert hb] at he
  exact testable_of_card (k.restricted_surjective hx hx' hb) (by omega)

private theorem short_kernel (hh : Testable X D) (hc : D.card < m) :
    ∃ z : Fin m → F2, z ≠ 0 ∧ hammingNorm z ≤ 2 ∧ ∀ i ∈ D, (X *ᵥ z) i = 0 := by
  let L := X.submatrix (fun i : D => i.val) id
  by_cases hz : ∃ s, L.col s = 0
  · obtain ⟨s, hs⟩ := hz
    refine ⟨Pi.single s 1, ?_, (hammingNorm_single_le s _).trans (by decide), ?_⟩
    · intro he
      have h' := congrFun he s
      rw [Pi.single_eq_same] at h'
      exact one_ne_zero h'
    · intro i hi
      rw [mulVec_single_one]
      exact congrFun hs ⟨i, hi⟩
  have hlt : (univ.image L.col).card < (univ : Finset (Fin m)).card := by
    have hn : 0 ∉ univ.image L.col := fun h => by
      obtain ⟨s, _, hs⟩ := mem_image.mp h
      exact hz ⟨s, hs⟩
    have he : traces X D = univ.image L.col := erase_eq_of_notMem hn
    rw [← he, card_univ, Fintype.card_fin]
    exact hh.card_le.trans_lt hc
  obtain ⟨s, _, r, _, hn, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := L.col) (fun _ hs => mem_image_of_mem _ hs)
  refine ⟨Pi.single s 1 - Pi.single r 1, ?_, ?_, ?_⟩
  · intro h
    have he' := congrFun (sub_eq_zero.mp h) s
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hn] at he'
    exact one_ne_zero he'
  · exact (hammingNorm_sub_le _ _).trans
      (Nat.add_le_add (hammingNorm_single_le s _) (hammingNorm_single_le r _))
  · intro i hi
    rw [mulVec_sub, mulVec_single_one, mulVec_single_one, Pi.sub_apply]
    exact sub_eq_zero.mpr (congrFun he ⟨i, hi⟩)

theorem col_of_min (k : RepBasis K) (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hmin : (splitMasks K (m + 1) t).card = m * (m + 1).choose t) : K.ColWeightLe 2 := by
  intro j
  obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [Fintype.card_fin]; omega : 1 < Fintype.card (Fin (m + 1))) j
  obtain ⟨X, hx, hx'⟩ := k.normalized_inverse a
  let D := (univ.erase j).erase a
  have hc : D.card = m - 1 := by
    unfold D
    rw [card_erase_of_mem (mem_erase.mpr ⟨ha, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hh := k.testable_of_min (D := D) ht hm hmin hx hx' (notMem_erase a (univ.erase j))
    (by rw [hc]; omega)
  obtain ⟨z, hz, hw, hu⟩ := short_kernel hh (by rw [hc]; omega)
  have h₁ : X *ᵥ z = Pi.single j ((X *ᵥ z) j) := by
    funext i
    rcases eq_or_ne i j with rfl | h
    · rw [Pi.single_eq_same]
    rw [Pi.single_eq_of_ne h]
    rcases eq_or_ne i a with rfl | h'
    · change ∑ s, X i s * z s = 0
      exact sum_eq_zero fun s _ => mul_eq_zero_of_left (hx' s) _
    · exact hu i (mem_erase.mpr ⟨h', mem_erase.mpr ⟨h, mem_univ _⟩⟩)
  have h₂ := congrArg K.mulVec h₁
  rw [mulVec_mulVec, hx, one_mulVec] at h₂
  rcases F2.eq_zero_or_eq_one ((X *ᵥ z) j) with h | h
  · rw [h, Pi.single_zero, mulVec_zero] at h₂
    exact (hz h₂).elim
  · rw [h, mulVec_single_one] at h₂
    rwa [← h₂]

private theorem two_test {R S : Type} [Fintype S] {L : Matrix R S F2} (f : (R → F2) → F2)
    (hf : f 0 = 0) {x : S → F2} (hw : hammingNorm x ≤ 2) (hx : L *ᵥ x = 0) :
    x ⬝ᵥ (fun s => f (L.col s)) = 0 := by
  classical
  let T := univ.filter fun s => x s ≠ 0
  have he (g : S → F2) : ∑ s ∈ T, g s = x ⬝ᵥ g := by
    refine Eq.trans ?_ (sum_filter_of_ne (p := fun s => x s ≠ 0)
      (f := fun s => x s * g s) fun s _ h => left_ne_zero_of_mul h)
    refine sum_congr rfl fun s hs => ?_
    rw [F2.eq_one_of_ne_zero (mem_filter.mp hs).2, one_mul]
  have hi (i) : ∑ s ∈ T, L.col s i = 0 := by
    rw [he, dotProduct_comm]
    exact congrFun hx i
  rw [← he]
  change T.card ≤ 2 at hw
  rcases show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega with h | h | h
  · rw [card_eq_zero.mp h, sum_empty]
  · obtain ⟨s, hs⟩ := card_eq_one.mp h
    simp only [hs, sum_singleton] at hi ⊢
    rw [show L.col s = 0 from funext hi, hf]
  · obtain ⟨s, r, hn, hs⟩ := card_eq_two.mp h
    rw [hs, sum_pair hn]
    have hh : L.col s = L.col r := by
      funext i
      specialize hi i
      rwa [hs, sum_pair hn, add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at hi
    rw [hh, F2.add_self]

theorem testable_of_col (k : RepBasis K) (hw : K.ColWeightLe 2)
    (hx : K * X = 1) (hx' : ∀ s, X a s = 0) (ha : a ∉ D) : Testable X D := by
  intro v hv
  let L := X.submatrix (fun i : D => i.val) id
  let f (w : D → F2) : F2 := if w = v then 1 else 0
  let z (s) := f (L.col s)
  let u := Kᵀ *ᵥ z
  have hu (j : Fin (m + 1)) (hj : j ∉ D) (hn : j ≠ a) : u j = 0 := by
    have hh : L *ᵥ K.col j = 0 := by
      funext i
      change (X *ᵥ K.col j) i.val = 0
      rw [← mulVec_single_one, k.normalized_solve hx hx' (Pi.single_eq_of_ne hn.symm _),
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem i.property hj)]
    exact two_test f (ite_eq_right hv.symm) (hw j) hh
  refine ⟨dotProductBilin F2 F2 (fun i : D => u i.val), fun w hw' => ?_⟩
  obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_erase.mp hw').2
  change ∑ i : D, u i.val * X i.val s = z s
  have he : ∑ i ∈ D, u i * X i s = u ⬝ᵥ X.col s := by
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    rcases eq_or_ne j a with rfl | hn
    · exact mul_eq_zero_of_right _ (hx' s)
    · exact mul_eq_zero_of_left (hu j hj hn) _
  rw [← sum_subtype D (fun i => Iff.rfl) (fun i => u i * X i s), he,
    dotProduct_comm, dotProduct_transpose_mulVec, ← mulVec_single_one,
    mulVec_mulVec, hx, one_mulVec, dotProduct_single_one]

/-- **Rigidity of the minimum split count.** For any basis at odd
distance at least five, the minimum is reached exactly at maximum
column weight two. -/
theorem split_eq_iff (k : RepBasis K) (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1) :
    (splitMasks K (m + 1) t).card = m * (m + 1).choose t ↔ K.ColWeightLe 2 := by
  refine ⟨k.col_of_min ht hm, fun hw => (k.split_min_iff hm).mpr ?_⟩
  intro C hc
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨X, hx, hx'⟩ := k.normalized_inverse a
  have hh := (k.testable_of_col hw hx hx' (notMem_erase a C)).card_le
  rw [card_erase_of_mem ha, hc] at hh
  refine le_antisymm ?_ (k.split_fiber hc hm).1
  rw [splits, k.split_fiber_eq ha hc hm hx hx']
  omega

end HGP.RepBasis
