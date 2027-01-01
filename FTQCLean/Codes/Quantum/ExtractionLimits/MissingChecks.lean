/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CutIncidence
import FTQCLean.Codes.Quantum.ExtractionLimits.SiteForm

/-!
# Cut entanglement from a common subspace of stabilizers

A loss of `t` independent checks costs at most `w t` across the entire
partition, even with arbitrarily many blocks. Here `w` can count touched
blocks instead of qubits. The estimate uses no independence assumption on
the generators, no degree bound and no condition on how the subspace arose.
-/

open Module Symp Finset

namespace StabCode

variable {ι β κ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  {S : StabCode ι} {G : κ → Pauli ι} {w : ℕ}

/-- **Shared missing directions.** For `w > 2` the sum of the surviving
cut pairs is at least `w k / (w - 2) - w t`, where `t = rank S - dim V`. -/
theorem IsGeneratedBy.shared_loss (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (Fintype.fiber f i : Set ι))
    (hw : ∀ j, ((G j).support.image f).card ≤ w) {V : Submodule F2 (Symp ι F2)}
    (hv : V ≤ S.hat) :
    w * S.numLogical ≤ (w - 2) *
      ((∑ i, pairCount (V.map (Symp.restrict (Fintype.fiber f i : Set ι)))) +
        w * (S.rank - finrank F2 V)) := by
  let r := fun i => Symp.restrict (K := F2) (Fintype.fiber f i : Set ι)
  have hh (i : β) : S.cutEbits (Fintype.fiber f i) + finrank F2 (V.map (r i)) ≤
      pairCount (V.map (r i)) + finrank F2 (S.cutSpace (Fintype.fiber f i)) := by
    have h := pairCount_map_loss (Submodule.map_mono (f := r i) hv) LinearMap.id
    rw [Submodule.map_id, Submodule.map_id] at h
    exact h
  have hs := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib, sum_add_distrib] at hs
  have hi := hG.cut_incidence f hc hw
  have hr := hG.sum_restriction_loss f hw hv
  refine le_trans (b := (w - 2) * ∑ i, S.cutEbits (Fintype.fiber f i)) ?_ ?_
  · rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le ((add_comm _ _).trans_le hi)
  apply Nat.mul_le_mul_left
  unfold r at hs
  omega

end StabCode
