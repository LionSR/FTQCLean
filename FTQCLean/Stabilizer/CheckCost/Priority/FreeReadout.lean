/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckColumns
import FTQCLean.Stabilizer.CheckCost.Priority.FreeSites
import FTQCLean.Symplectic.EmbedSites

/-!
# Restricting stabilizer checks to free sites

Every stabilizer with `k` logical qubits admits `k` sites on which
no nonzero error can belong to the stabilizer. On that restriction,
the checks separate all errors of weight at most half the distance
rounded down (excluding the midpoint for even distances). They need
no longer commute. This eliminates purity from bounds depending
only on injectivity and row supports.
-/

open Finset Symp Symp.Checks

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] {g : κ → Symp ι F2} {t : ℕ}

theorem injOn_ball
    (hd : ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v < 2 * t + 1 → v = 0) :
    Set.InjOn (readout g) {v | weight v ≤ t} := by
  intro v hv w hw h
  apply sub_eq_zero.mp
  refine hd _ (mem_dual_iff.mpr (by rw [map_sub, h, sub_self])) ?_
  rw [sub_eq_add_neg]
  have hh := weight_add_le v (-w)
  rw [weight_neg] at hh
  change weight v ≤ t at hv
  change weight w ≤ t at hw
  omega

end Symp.Checks

namespace StabCode

variable {ι α κ : Type*} [Fintype ι] [Fintype α]
  {S : StabCode ι} {M : κ → Pauli ι} {d : ℕ}

/-- A site restriction with the distance test of a pure code, even
when the original stabilizer contains checks of low weight. -/
theorem IsGeneratedBy.free_restriction (hM : S.IsGeneratedBy M) (hd : S.DistGE d)
    (f : α ↪ ι) (hf : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0) :
    ∀ v ∈ dual (Submodule.span F2 (Set.range fun j => comap f (M j).toSymp)),
      weight v < d → v = 0 := by
  classical
  intro v hv hw
  have hm : embedSites f v ∈ S.hat := by
    refine distGE_iff_symp.mp hd _ ?_ (by rwa [weight_embedSites])
    rw [hM.hat_eq, mem_dual_span, Set.forall_mem_range]
    intro j
    rw [form_embedSites]
    exact mem_dual_span.mp hv _ (Set.mem_range_self j)
  have hz := hf _ hm (by rw [support_embedSites, coe_image]; exact Set.image_subset_range _ _)
  simpa using congrArg (comap f) hz

/-- **Reduction for arbitrary distance.** It suffices to bound
the support cost of a list of (possibly noncommuting) tests on `k`
sites with no nonzero kernel word of weight below `d`. -/
theorem IsGeneratedBy.exists_restricted_checks (hM : S.IsGeneratedBy M) (hd : S.DistGE d) :
    ∃ g : κ → Symp (Fin S.numLogical) F2,
      (∀ j, weight (g j) ≤ (M j).weight) ∧
      ∀ v ∈ dual (Submodule.span F2 (Set.range g)), weight v < d → v = 0 := by
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  exact ⟨_, fun j => weight_comap_le f (M j).toSymp, hM.free_restriction hd f hf⟩

end StabCode
