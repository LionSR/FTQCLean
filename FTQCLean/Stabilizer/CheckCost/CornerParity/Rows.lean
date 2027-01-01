/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Corners.Moment

/-!
# Row parities of the local anticommutation graphs

Add the binary commutators with all the rows at one site. The
result is either empty or a syndrome at that site. It has even
weight. Commutation makes the sum over sites zero at every row.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype κ] (g : κ → Symp ι F2)

/-- Locally odd-degree vertices in the anticommutation graph. -/
def oddRows (i : ι) := univ.filter fun j => ∑ k, cross g i j k ≠ 0

theorem oddRows_sum (i : ι) (j : κ) :
    ∑ k, cross g i j k = g j (.inl i) * (∑ k, g k (.inr i)) +
      (∑ k, g k (.inl i)) * g j (.inr i) := by
  simp only [cross, sum_add_distrib, mul_sum, sum_mul]

theorem oddRows_eq (i : ι) :
    ((∑ j, g j (.inl i)) = 0 ∧ (∑ j, g j (.inr i)) = 0 ∧ oddRows g i = ∅) ∨
      ∃ t, oddRows g i = labels g (i, t) := by
  rcases F2.eq_zero_or_eq_one (∑ j, g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (∑ j, g j (.inr i)) with hz | hz
  · exact Or.inl ⟨hx, hz, by simp [oddRows, oddRows_sum, hx, hz]⟩
  · exact Or.inr ⟨0, by simp [oddRows, oddRows_sum, hx, hz, labels, columns, triple]⟩
  · exact Or.inr ⟨1, by simp [oddRows, oddRows_sum, hx, hz, labels, columns, triple]⟩
  exact Or.inr ⟨2, by simp [oddRows, oddRows_sum, hx, hz, labels, columns, triple]⟩

private theorem card_cast (f : κ → F2) : (↑(#(univ.filter fun j => f j ≠ 0)) : F2) = ∑ j, f j := by
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rcases F2.eq_zero_or_eq_one (f j) with h | h <;> simp [h]

theorem oddRows_even (i : ι) : 2 ∣ #(oddRows g i) := by
  rw [← ZMod.natCast_eq_zero_iff, oddRows, card_cast]
  simp only [oddRows_sum, sum_add_distrib, ← sum_mul, ← mul_sum, F2.add_self]

theorem labels_cast (i : ι) (t : Fin 3) :
    (↑(#(labels g (i, t))) : F2) = ∑ j, columns g (i, t) j := card_cast _

theorem oddRows_zero {i : ι} (h : ∀ t, 2 ∣ #(labels g (i, t))) : oddRows g i = ∅ := by
  have hx : (∑ j, g j (.inl i)) = 0 :=
    (labels_cast g i 0).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (h _))
  have hz : (∑ j, g j (.inr i)) = 0 :=
    (labels_cast g i 1).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (h _))
  simp [oddRows, oddRows_sum, hx, hz]

theorem oddRows_repeated [Fintype ι] (ho : ∀ j k, form (g j) (g k) = 0)
    {i : ι} {j : κ} (hj : j ∈ oddRows g i) : ∃ l, l ≠ i ∧ j ∈ oddRows g l := by
  classical
  by_contra! hh
  have h : ∑ a, ∑ k, cross g a j k = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    simpa only [cross, form_eq_add, dotProduct, ← sum_add_distrib, x_apply, z_apply] using ho j k
  have he (l : ι) (hl : l ≠ i) : ∑ k, cross g l j k = 0 := by
    by_contra hn
    exact hh l hl (mem_filter.mpr ⟨mem_univ _, hn⟩)
  rw [sum_eq_single_of_mem i (mem_univ _) (fun l _ hl => he l hl)] at h
  exact (mem_filter.mp hj).2 h

variable [Fintype ι] [DecidableEq ι]

/-- Rows carrying a nonidentity Pauli at a given site. -/
def active (i : ι) := univ.filter fun j => i ∈ support (g j)

theorem active_eq [DecidableEq κ] (i : ι) :
    active g i = xr g i ∪ zr g i ∪ yr g i := by
  ext j
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    simp [active, xr, yr, zr, hx, hz]

theorem label_active (i : ι) (t : Fin 3) : labels g (i, t) ⊆ active g i := by
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra h
  obtain ⟨hx, hz⟩ := notMem_support.mp h
  apply (mem_filter.mp hj).2
  fin_cases t <;> simp [columns, triple, hx, hz]

theorem label_le (i : ι) (t : Fin 3) : #(labels g (i, t)) ≤ siteLoad g i :=
  card_le_card (label_active g i t)

theorem oddRows_le (i : ι) : #(oddRows g i) ≤ siteLoad g i := by
  rcases oddRows_eq g i with h | ⟨t, ht⟩
  · simp [h.2.2]
  rw [ht]
  exact label_le g i t

theorem label_sum (i : ι) :
    #(labels g (i, 0)) + #(labels g (i, 1)) + #(labels g (i, 2)) = 2 * siteLoad g i := by
  have h : (∑ t, #(labels g (i, t))) = 2 * siteLoad g i := local_weight g i
  rwa [Fin.sum_univ_three] at h

/-- Both rows must carry odd parity when there are exactly
two incidences and no zero column. -/
theorem oddRows_two {i : ι} (hl : siteLoad g i = 2) (hp : ∀ t, 1 ≤ #(labels g (i, t))) :
    oddRows g i = active g i := by
  rcases oddRows_eq g i with ⟨hx, hz, _⟩ | ⟨t, ht⟩
  · have hx' : 2 ∣ #(labels g (i, 0)) :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((labels_cast g i 0).trans hx)
    have hz' : 2 ∣ #(labels g (i, 1)) :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((labels_cast g i 1).trans hz)
    have := label_sum g i
    have := hp 0
    have := hp 1
    have := hp 2
    omega
  have hh := oddRows_even g i
  rw [ht] at hh ⊢
  apply eq_of_subset_of_card_le (label_active g i t)
  change siteLoad g i ≤ _
  have := hp t
  omega

/-- At load three a site either has a label of size at most
one, or has a zero parity contribution. -/
theorem oddRows_three {i : ι} (hl : siteLoad g i = 3) (hp : ∀ t, 2 ≤ #(labels g (i, t))) :
    oddRows g i = ∅ := by
  have := label_sum g i
  have := hp 0
  have := hp 1
  have := hp 2
  apply oddRows_zero
  intro t
  rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;> omega

end Symp.Checks.Corners
