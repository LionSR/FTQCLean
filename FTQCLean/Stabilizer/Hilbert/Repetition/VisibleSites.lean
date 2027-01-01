/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SplitBounds

/-!
# Additional cuts certified by unmarked sites

Suppose at least three checks through an unmarked site have all
their other sites marked. A difference of two unit-syndrome solutions
has syndrome weight at most two. If it vanishes on the marked sites
it must then vanish at this site as well. The extra coordinate costs
one dimension yet introduces no new column patterns.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}
  {C : Finset (Fin (m + 1))} {a : Fin (m + 1)}
  {X : Matrix (Fin (m + 1)) (Fin m) F2} {D : Finset (Fin (m + 1))}

open scoped Classical in
/-- Unmarked sites determined by three checks whose other sites
are all marked. -/
noncomputable def determined (K : Matrix (Fin m) (Fin (m + 1)) F2) (C : Finset (Fin (m + 1))) :=
  univ.filter fun j => j ∉ C ∧
    3 ≤ #{s | K s j ≠ 0 ∧ ∀ i, K s i ≠ 0 → i ≠ j → i ∈ C}

theorem zero_of_determined {j : Fin (m + 1)} (hj : j ∈ determined K C)
    {u : Fin (m + 1) → F2} (hu : hammingNorm (K *ᵥ u) ≤ 2) (hh : ∀ i ∈ C, u i = 0) :
    u j = 0 := by
  classical
  by_contra he
  have h := (mem_filter.mp hj).2.2
  refine (by decide : ¬ 3 ≤ 2) (h.trans (le_trans (card_le_card ?_) hu))
  intro s hs
  obtain ⟨_, hn, hc⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change ∑ i, K s i * u i ≠ 0
  rw [sum_eq_single j]
  · exact mul_ne_zero hn he
  · intro i _ hi
    by_cases h₀ : K s i = 0
    · exact mul_eq_zero_of_left h₀ _
    exact mul_eq_zero_of_right _ (hh i (hc i h₀ hi))
  · exact fun h' => (h' (mem_univ _)).elim

private theorem determined_no_new (hx : K * X = 1) (hx' : ∀ s, X a s = 0) :
    (traces X (C.erase a ∪ determined K C)).card ≤ (traces X (C.erase a)).card := by
  let D := C.erase a
  let E := D ∪ determined K C
  let r (v : E → F2) (i : D) := v ⟨i.val, mem_union_left _ i.property⟩
  have lift (v : E → F2) (hv : v ∈ traces X E) :
      ∃ x, hammingNorm (K *ᵥ x) ≤ 1 ∧ x a = 0 ∧ ∀ i : E, x i.val = v i := by
    obtain ⟨s, _, rfl⟩ := mem_image.mp (mem_erase.mp hv).2
    refine ⟨X.col s, ?_, hx' s, fun _ => rfl⟩
    rw [← mulVec_single_one, mulVec_mulVec, hx, one_mulVec]
    exact hammingNorm_single_le _ _
  have lift_zero (u : Fin (m + 1) → F2) (hu : hammingNorm (K *ᵥ u) ≤ 2) (hz : u a = 0)
      (hd : ∀ i : D, u i.val = 0) (i : E) : u i.val = 0 := by
    rcases mem_union.mp i.property with h | h
    · exact hd ⟨_, h⟩
    apply zero_of_determined h hu
    intro j hj
    rcases eq_or_ne j a with rfl | hn
    · exact hz
    exact hd ⟨_, mem_erase.mpr ⟨hn, hj⟩⟩
  refine card_le_card_of_injOn r ?_ ?_
  · intro v hv
    obtain ⟨hn, hv'⟩ := mem_erase.mp hv
    refine mem_erase.mpr ⟨?_, ?_⟩
    · intro h
      obtain ⟨x, h₁, hz, he⟩ := lift v hv
      apply hn
      funext i
      rw [← he]
      exact lift_zero x (h₁.trans (by decide)) hz
        (fun j => (he ⟨_, mem_union_left _ j.property⟩).trans (congrFun h j)) i
    · obtain ⟨s, _, rfl⟩ := mem_image.mp hv'
      exact mem_image.mpr ⟨s, mem_univ _, rfl⟩
  · intro v hv w hw h
    obtain ⟨x, h₁, hx₀, he⟩ := lift v hv
    obtain ⟨y, h₂, hy₀, hf⟩ := lift w hw
    funext i
    rw [← he, ← hf]
    refine sub_eq_zero.mp (lift_zero (x - y) ?_ ?_ ?_ i)
    · rw [mulVec_sub]
      exact (hammingNorm_sub_le _ _).trans (Nat.add_le_add h₁ h₂)
    · rw [Pi.sub_apply, hx₀, hy₀, sub_zero]
    · intro j
      let l : E := ⟨j.val, mem_union_left _ j.property⟩
      change x l.val - y l.val = 0
      rw [he, hf]
      exact sub_eq_zero.mpr (congrFun h j)

/-- **Local excess over the split-count minimum.** Every determined
coordinate contributes two additional ordered splits at this mask. -/
theorem splits_of_determined (k : RepBasis K) (ht : C.card = t) (hm : m + 1 = 2 * t - 1) :
    m + 2 * (determined K C).card ≤ splits K t C := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨X, hx, hx'⟩ := k.normalized_inverse a
  rw [splits, k.split_fiber_eq ha ht hm hx hx']
  have hn : a ∉ C.erase a ∪ determined K C := by
    intro h
    exact (mem_filter.mp ((mem_union.mp h).resolve_left (notMem_erase _ _))).2.1 ha
  have hd : Disjoint (C.erase a) (determined K C) :=
    disjoint_left.mpr fun j hj h => (mem_filter.mp h).2.1 (mem_of_mem_erase hj)
  have he := (distinct_columns (k.restricted_surjective hx hx' hn)).trans
    (determined_no_new (C := C) hx hx')
  rw [Fintype.card_coe, card_union_of_disjoint hd, card_erase_of_mem ha, ht] at he
  omega

end HGP.RepBasis
