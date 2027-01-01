/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.IsolatedWork
import FTQCLean.Stabilizer.CheckCost.Layouts.CleanSites
import FTQCLean.Stabilizer.CodeFamilies.EAQECC
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap

/-!
# The rank budget for sites touched twice

For any measured row, all weight-one errors giving only this
syndrome bit agree modulo the stabilizer. Adjoin one representative
of each such syndrome to the stabilizer. The enlarged space
contains both Pauli axes on sites touched at most twice, except
possibly a fixed site touched twice. These sites thus use two
dimensions each, which cannot be visible on the rest.
-/

open Finset Module Symp Symp.Checks

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι}

omit [Fintype ι] in
/-- Decomposition into the X and Z axes on each occupied site. -/
theorem sum_axes {D : Finset ι} {v : Symp ι F2} (hv : v ∈ supported (D : Set ι)) :
    ∑ i ∈ D, (v (.inr i) • letter (i, 0) + v (.inl i) • letter (i, 1)) = v := by
  let u (i : ι) := v (.inr i) • letter (i, 0) + v (.inl i) • letter (i, 1)
  have he : ∑ i ∈ D, u i = v := by
    funext j
    rcases j with j | j
    · by_cases hj : j ∈ D
      · rw [Finset.sum_apply, sum_eq_single_of_mem j hj (fun i _ hi => ?_)]
        · simp [u, letter]
        simp [u, letter, hi.symm]
      rw [Finset.sum_apply, (mem_supported.mp hv j hj).1]
      exact sum_eq_zero fun i hi => by
        have hh : j ≠ i := fun e => hj (e.symm ▸ hi)
        simp [u, letter, hh]
    by_cases hj : j ∈ D
    · rw [Finset.sum_apply, sum_eq_single_of_mem j hj (fun i _ hi => ?_)]
      · simp [u, letter]
      simp [u, letter, hi.symm]
    rw [Finset.sum_apply, (mem_supported.mp hv j hj).2]
    exact sum_eq_zero fun i hi => by
      have hh : j ≠ i := fun e => hj (e.symm ▸ hi)
      simp [u, letter, hh]
  exact he

omit [Fintype ι] in
theorem supported_le_of_axes {V : Submodule F2 (Symp ι F2)} {D : Finset ι}
    (h : ∀ i ∈ D, letter (i, 0) ∈ V ∧ letter (i, 1) ∈ V) :
    supported (D : Set ι) ≤ V := by
  intro v hv
  have he := sum_axes hv
  exact he ▸ V.sum_mem (fun i hi => V.add_mem (V.smul_mem _ (h i hi).1)
    (V.smul_mem _ (h i hi).2))

omit [Fintype ι] in
theorem letter_third (i : ι) : letter (i, 0) + letter (i, 1) = letter (i, 2) := by
  ext (j | j) <;> simp [letter]

omit [Fintype κ] in
theorem IsGeneratedBy.equal_columns (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {p q : ι × Fin 3} (he : columns (fun j => (M j).toSymp) p =
      columns (fun j => (M j).toSymp) q) : letter p - letter q ∈ S.hat := by
  apply distGE_iff_symp.mp hd
  · rw [hm.hat_eq, mem_dual_iff, map_sub, readout_letter, readout_letter, he, sub_self]
  rw [sub_eq_add_neg]
  have hh := weight_add_le (letter p) (-letter q)
  rw [weight_neg, weight_letter, weight_letter] at hh
  omega

/-- One extra vector per selected row suffices for the corresponding
singleton labels.
Zero labels already lie in the stabilizer. -/
theorem IsGeneratedBy.light_space_on (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (T : Finset κ) :
    ∃ V : Submodule F2 (Symp ι F2), S.hat ≤ V ∧ finrank F2 V ≤ S.rank + #T ∧
      ∀ p, #(labels (fun j => (M j).toSymp) p) ≤ 1 →
        labels (fun j => (M j).toSymp) p ⊆ T → letter p ∈ V := by
  classical
  let g (j : κ) := (M j).toSymp
  have hr (j : ↥T) : ∃ v, ∀ p, labels g p = {j.val} → letter p - v ∈ S.hat := by
    by_cases h : ∃ q, labels g q = {j.val}
    · obtain ⟨q, hq⟩ := h
      exact ⟨letter q, fun p hp => hm.equal_columns hd (labels_injective (hp.trans hq.symm))⟩
    exact ⟨0, fun p hp => (h ⟨p, hp⟩).elim⟩
  choose v hv using hr
  let W := Submodule.span F2 (Set.range v)
  refine ⟨S.hat ⊔ W, le_sup_left, ?_, fun p hp ht => ?_⟩
  · have hh := Submodule.finrank_sup_add_finrank_inf_eq S.hat W
    have hw : finrank F2 W ≤ #T := by
      rw [← Fintype.card_coe T]
      exact finrank_range_le_card _
    rw [rank]
    omega
  rcases Nat.eq_zero_or_pos (#(labels g p)) with h | h
  · apply (le_sup_left : S.hat ≤ S.hat ⊔ W)
    apply distGE_iff_symp.mp hd _ _ (by rw [weight_letter]; decide)
    rw [hm.hat_eq, mem_dual_iff, readout_letter]
    exact hammingNorm_eq_zero.mp h
  obtain ⟨j, hj⟩ := card_eq_one.mp (hp.antisymm h)
  let a : ↥T := ⟨j, ht (by rw [hj]; simp)⟩
  exact Submodule.mem_sup.mpr ⟨_, hv a p hj, _, Submodule.subset_span (Set.mem_range_self a),
    sub_add_cancel _ _⟩

/-- One extra vector per row suffices for all singleton labels.
Zero labels already lie in the stabilizer. -/
theorem IsGeneratedBy.light_space (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    ∃ V : Submodule F2 (Symp ι F2), S.hat ≤ V ∧ finrank F2 V ≤ S.rank + Fintype.card κ ∧
      ∀ p, #(labels (fun j => (M j).toSymp) p) ≤ 1 → letter p ∈ V := by
  obtain ⟨V, hs, hv, hp⟩ := hm.light_space_on hd univ
  exact ⟨V, hs, by simpa using hv, fun p h => hp p h (subset_univ _)⟩

/-- Spanning all letters of syndrome weight at most one suffices
for the two Pauli axes of a nonfixed site touched at most twice. -/
theorem IsGeneratedBy.light_axes_at (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {V : Submodule F2 (Symp ι F2)}
    (i : ι) (hp : ∀ t, #(labels (fun j => (M j).toSymp) (i, t)) ≤ 1 → letter (i, t) ∈ V)
    (hl : siteLoad (fun j => (M j).toSymp) i ≤ 2)
    (hf : ∀ t, letter (i, t) ∈ S.hat → i ∈ singles M) :
    letter (i, 0) ∈ V ∧ letter (i, 1) ∈ V := by
  let g := fun j => (M j).toSymp
  let w (t : Fin 3) := hammingNorm (columns g (i, t))
  have he : w 0 + w 1 + w 2 = 2 * siteLoad g i := by
    simpa only [Fin.sum_univ_three] using local_weight g i
  have hb (t : Fin 3) (h : w t = 0) : siteLoad g i ≤ 1 := by
    apply (mem_filter.mp (hf t ?_)).2
    apply distGE_iff_symp.mp hd _ _ (by rw [weight_letter]; decide)
    rw [hm.hat_eq, mem_dual_iff, readout_letter]
    exact hammingNorm_eq_zero.mp h
  have hw : siteLoad g i ≤ 2 := hl
  have ha : w 0 ≤ 1 ∧ w 1 ≤ 1 ∨ w 0 ≤ 1 ∧ w 2 ≤ 1 ∨ w 1 ≤ 1 ∧ w 2 ≤ 1 := by
    have := hb 0
    have := hb 1
    have := hb 2
    omega
  have hx (t : Fin 3) (h : w t ≤ 1) : letter (i, t) ∈ V := hp _ h
  rcases ha with h | h | h
  · exact ⟨hx 0 h.1, hx 1 h.2⟩
  · have hh := V.sub_mem (hx 2 h.2) (hx 0 h.1)
    rw [← letter_third, add_sub_cancel_left] at hh
    exact ⟨hx 0 h.1, hh⟩
  have hh := V.sub_mem (hx 2 h.2) (hx 1 h.1)
  rw [← letter_third, add_sub_cancel_right] at hh
  exact ⟨hh, hx 1 h.1⟩

/-- Spanning all letters of syndrome weight at most one suffices
for the two Pauli axes of a nonfixed site touched at most twice. -/
theorem IsGeneratedBy.light_axes (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {V : Submodule F2 (Symp ι F2)}
    (hp : ∀ p, #(labels (fun j => (M j).toSymp) p) ≤ 1 → letter p ∈ V)
    (i : ι) (hl : siteLoad (fun j => (M j).toSymp) i ≤ 2)
    (hf : ∀ t, letter (i, t) ∈ S.hat → i ∈ singles M) :
    letter (i, 0) ∈ V ∧ letter (i, 1) ∈ V := by
  exact hm.light_axes_at hd i (fun t => hp (i, t)) hl hf

omit [Fintype κ] in
/-- A space containing both axes on `D` must pay their dimensions
in addition to the visible rank on its complement. -/
theorem rank_off_supported (D : Finset ι) {V : Submodule F2 (Symp ι F2)}
    (hs : S.hat ≤ V) (hu : supported (D : Set ι) ≤ V) :
    finrank F2 (S.hat.map (comap (fun i : ↥(Dᶜ) => i.val))) + 2 * #D ≤
      finrank F2 V := by
  let f := comap (K := F2) (fun i : ↥(Dᶜ) => i.val)
  have hk : supported (D : Set ι) ≤ V ⊓ LinearMap.ker f := by
    refine le_inf hu fun v h => LinearMap.mem_ker.mpr ?_
    ext (i | i)
    · exact (mem_supported.mp h i.val (mem_compl.mp i.property)).1
    exact (mem_supported.mp h i.val (mem_compl.mp i.property)).2
  have he := Submodule.finrank_mono hk
  rw [finrank_supported] at he
  exact (Nat.add_le_add (Submodule.finrank_mono (Submodule.map_mono (f := f) hs)) he).trans
    (V.finrank_map_add_finrank_inf_ker f).le

/-- **Loss of visible rank.** The check list may be redundant.
The only excluded sites are fixed qubits touched exactly twice. -/
theorem IsGeneratedBy.double_rank (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (D : Finset ι) (hl : ∀ i ∈ D, siteLoad (fun j => (M j).toSymp) i ≤ 2)
    (hf : ∀ i ∈ D, ∀ t, letter (i, t) ∈ S.hat → i ∈ singles M) :
    finrank F2 (S.hat.map (comap (fun i : ↥(Dᶜ) => i.val))) + 2 * #D ≤
      S.rank + Fintype.card κ := by
  obtain ⟨V, hs, hv, hp⟩ := hm.light_space hd
  have hu : supported (D : Set ι) ≤ V := by
    apply supported_le_of_axes
    intro i hi
    exact hm.light_axes hd hp i (hl i hi) (hf i hi)
  exact (rank_off_supported D hs hu).trans hv

end StabCode
