/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CornerParity.Reduction

/-!
# Exchange of short checks at minimum incidence cost

If a stabilizer of weight at most two uses a row of weight
three or more in its expansion, replace that row and lower the
work. Thus all degeneracies between one-site syndromes live on
the union of the supports of the short rows.
-/

open Finset Symp Symp.Checks

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Sites exposed to checks of weight at most two. -/
def shortSites (g : κ → Symp ι F2) :=
  (univ.filter fun j => weight (g j) ≤ 2).biUnion fun j => support (g j)

/-- Every one-site label is nonempty here. Distinctness is
required only on the sites outside the given exceptional set. -/
structure SeparatedOff (g : κ → Symp ι F2) (U : Finset ι) : Prop where
  positive : ∀ i t, 1 ≤ #(labels g (i, t))
  unique : ∀ p q : ι × Fin 3, p.1 ∉ U → q.1 ∉ U → labels g p = labels g q → p = q

end Symp.Checks

namespace StabCode.Work

variable {n k : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
  {M : κ → Pauli (Fin n)}

/-- Any row used to produce a word in the stabilizer has weight
no greater than that word in an optimal presentation. -/
theorem exchange (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + premium k)
    (c : κ → F2) {j : κ} (hj : c j ≠ 0) :
    (M j).weight ≤ weight (∑ b, c b • (M b).toSymp) := by
  classical
  let g (i) := (M i).toSymp
  let v := ∑ b, c b • g b
  let f := fun i => if i = j then v else g i
  have hf : S.hat = Submodule.span F2 (Set.range f) := by
    rw [hm.hat_eq]
    let W := Submodule.span F2 (Set.range f)
    have hmem (i : κ) (hi : i ≠ j) : g i ∈ W := by
      apply Submodule.subset_span
      exact ⟨i, ite_eq_right hi⟩
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = j
      · subst i
        have ha : v ∈ W := Submodule.subset_span ⟨j, ite_eq_left rfl⟩
        have hb : ∑ b ∈ univ.erase j, c b • g b ∈ W :=
          W.sum_mem fun b hb => W.smul_mem _ (hmem b (mem_erase.mp hb).1)
        unfold v at ha
        rw [← add_sum_erase _ _ (mem_univ j), F2.eq_one_of_ne_zero hj, one_smul] at ha
        exact (W.add_mem_iff_left hb).mp ha
      exact hmem i hi
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h (i) : g i ∈ Submodule.span F2 (Set.range g) :=
      Submodule.subset_span (Set.mem_range_self i)
    unfold f
    split
    · exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (h b)
    exact h _
  have hl := (of_span (Fintype.card_fin _) hf hd hk le_rfl).lower
  have he : (∑ i ∈ univ.erase j, weight (f i)) =
      ∑ i ∈ univ.erase j, (M i).weight := by
    refine sum_congr rfl fun i hi => ?_
    rw [show f i = g i from ite_eq_right (mem_erase.mp hi).1]
    rfl
  rw [← add_sum_erase _ _ (mem_univ j), he, show f j = v from ite_eq_left rfl] at hl
  rw [← add_sum_erase _ _ (mem_univ j)] at hw
  change _ ≤ weight v
  omega

theorem short_support (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + premium k)
    {v : Symp (Fin n) F2} (hv : v ∈ S.hat) (hl : weight v ≤ 2) :
    support v ⊆ shortSites (fun j => (M j).toSymp) := by
  rw [hm.hat_eq] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).mp hv
  let U := shortSites (fun j => (M j).toSymp)
  change ↑(support (∑ b, c b • (M b).toSymp)) ⊆ (U : Set (Fin n))
  apply mem_supported_iff.mp
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply mem_supported_iff.mpr
  intro i hi
  exact mem_biUnion.mpr
    ⟨j, mem_filter.mpr ⟨mem_univ _, (exchange hm hd hk hw c hj).trans hl⟩, hi⟩

/-- Only sites incident to a short check can have coincident
single-site labels. There are no fixed sites in the reduced code. -/
theorem separate_off_short (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + premium k)
    (hf : ∀ i t, letter (i, t) ∉ S.hat) :
    let g := fun j => (M j).toSymp
    SeparatedOff g (shortSites g) := by
  intro g
  constructor
  · intro i t
    by_contra! h
    apply hf i t
    apply distGE_iff_symp.mp hd _ _ (by rw [weight_letter]; decide)
    rw [hm.hat_eq, mem_dual_iff, readout_letter]
    exact hammingNorm_eq_zero.mp (show #(labels g (i, t)) = 0 by omega)
  intro p q hp hq he
  let v := -letter p + letter q
  have hd' : v ∈ dual S.hat := by
    rw [hm.hat_eq, mem_dual_iff]
    change readout g v = 0
    rw [show v = -letter p + letter q from rfl, map_add, map_neg, readout_letter,
      readout_letter, labels_injective he, neg_add_cancel]
  have hv : weight v ≤ 2 := (weight_add_le _ _).trans (by simp)
  have hz := short_support hm hd hk hw (distGE_iff_symp.mp hd _ hd' (by omega)) hv
  have h : v = 0 := by
    apply weight_eq_zero.mp
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro i hi
    have hx := hz hi
    have hy := support_add_subset _ _ hi
    rw [support_neg, support_letter, support_letter] at hy
    rcases mem_union.mp hy with h | h
    · exact hp ((mem_singleton.mp h) ▸ hx)
    exact hq ((mem_singleton.mp h) ▸ hx)
  exact letter_injective (neg_add_eq_zero.mp h)

end StabCode.Work
