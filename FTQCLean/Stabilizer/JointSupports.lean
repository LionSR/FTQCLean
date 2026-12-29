/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.SupportSeparation
import FTQCLean.Circuit.Loss

/-!
# How many prescribed supports can one stabilizer correct?

A new bound for any family corrected by a single decoder.
Every two-member union must be erasure correctable. Choose
one commuting error per support and apply symplectic packing.
The result has no dependence on the weight or the length.
-/

open Finset Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Finset (Finset ι)} {S : StabCode ι}

/-- Every label assignment on these supports can be handled by
one decoder. Equivalently, all two-member unions are correctable
as heralded erasures. -/
def CorrectsFamily (S : StabCode ι) (G : Finset (Finset ι)) : Prop :=
  ∀ U ∈ G, ∀ V ∈ G, S.CorrectsErasure (U ∪ V)

theorem CorrectsFamily.down (h : S.CorrectsFamily G) :
    S.CorrectsFamily (G.biUnion powerset) := by
  intro A ha B hb
  obtain ⟨U, hu, hU⟩ := mem_biUnion.mp ha
  obtain ⟨V, hv, hV⟩ := mem_biUnion.mp hb
  apply correctsErasure_iff_symp.mpr
  rintro v ⟨hd, hs⟩
  exact correctsErasure_iff_symp.mp (h U hu V hv)
    ⟨hd, supported_mono (coe_subset.mpr
      (union_subset_union (mem_powerset.mp hU) (mem_powerset.mp hV))) hs⟩

/-- The check space separates all allowed labels modulo itself. -/
theorem CorrectsFamily.separates (h : S.CorrectsFamily G) : SeparatesSupports S.hat G := by
  intro v hv w hw he
  apply correctsErasure_iff_symp.mp (h _ hv _ hw)
  refine ⟨he, mem_supported_iff.mpr (coe_subset.mpr ?_)⟩
  rw [sub_eq_add_neg]
  simpa only [support_neg] using support_add_subset v (-w)

/-- At most one protected support per syndrome on average. In
particular this does not charge a factor for high weight or
allow any slack for degenerate codes. -/
theorem CorrectsFamily.packing (h : S.CorrectsFamily G) : #G ≤ 2 ^ S.rank := by
  simpa only [rank, F2, ZMod.card] using h.separates.packing

/-- All subpatterns count, even if only maximal supports are listed. -/
theorem CorrectsFamily.packing_down (h : S.CorrectsFamily G) :
    #(G.biUnion powerset) ≤ 2 ^ S.rank := h.down.packing

end StabCode
