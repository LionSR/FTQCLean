/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.DirectSum
import FTQCLean.Circuit.Loss

/-!
# Eliminating the decoder from a support guarantee

Two *unknown* error supports can share a decoder exactly when
their union could be corrected if its erasure were *known*.
The pairwise condition suffices simultaneously for any family
of supports, including codes with degenerate errors. The check
list may be redundant. This gives a formulation of minimax
memory reliability entirely in terms of erasures and events.
-/

open Finset IsLocalStochastic

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ} {block : J → B}
  {q : StageDecoder ι κ} {U V : Finset ι} {P : Finset ι → Prop}

omit [DecidableEq ι] in
theorem BadSupport.mono (hu : BadSupport S M q U) (h : U ⊆ V) : BadSupport S M q V := by
  obtain ⟨v, hv, he⟩ := hu
  exact ⟨v, hv.trans h, he⟩

/-- Split a vector at a union, assigning overlap to the first set. -/
theorem split_union {v : Symp ι F2} (hv : v.support ⊆ U ∪ V) :
    ∃ a b : Symp ι F2, a.support ⊆ U ∧ b.support ⊆ V ∧ a - b = v := by
  let a := Symp.restrict (U : Set ι) v
  refine ⟨a, a - v, coe_subset.mp (Symp.mem_supported_iff.mp
    (Symp.restrict_mem_supported _ _)), ?_, sub_sub_cancel _ _⟩
  intro i hi
  by_contra h
  by_cases hu : i ∈ U
  · simp [a, Symp.mem_support, hu] at hi
  have ht : i ∉ v.support := fun hh => h ((mem_union.mp (hv hh)).resolve_left hu)
  rw [Symp.notMem_support] at ht
  simp [a, Symp.mem_support, hu, ht] at hi

/-- A common correction on two supports forces their entire
union to contain no nontrivial logical Pauli. -/
theorem union_correctable (hm : S.IsGeneratedBy M)
    (hu : ¬BadSupport S M q U) (hv : ¬BadSupport S M q V) :
    S.CorrectsErasure (U ∪ V) := by
  rw [correctsErasure_iff_symp]
  intro v hv'
  obtain ⟨a, b, ha, hb, he⟩ := split_union (U := U) (V := V)
    (coe_subset.mp (Symp.mem_supported_iff.mp hv'.2))
  have hs := (hm.sympSyndrome_eq_iff a b).mpr (by rw [he]; exact hv'.1)
  have hx : a - q (sympSyndrome M a) ∈ S.hat := by_contra fun h => hu ⟨a, ha, h⟩
  have hy : b - q (sympSyndrome M b) ∈ S.hat := by_contra fun h => hv ⟨b, hb, h⟩
  rw [hs] at hx
  have ht := S.hat.sub_mem hx hy
  rwa [sub_sub_sub_cancel_right, he] at ht

/-- Every uncorrectable union must have at least one side
marked as potentially failing, including the case `U=V`. -/
def ObstructionCover (S : StabCode ι) (P : Finset ι → Prop) : Prop :=
  ∀ U V, ¬P U → ¬P V → S.CorrectsErasure (U ∪ V)

theorem bad_covers (hm : S.IsGeneratedBy M) (q : StageDecoder ι κ) :
    ObstructionCover S (BadSupport S M q) := fun _ _ => union_correctable hm

/-- Pick one representative in each accessible syndrome fiber.
The choice works on all the unmarked supports at once. -/
theorem ObstructionCover.decoder (h : ObstructionCover S P) (hm : S.IsGeneratedBy M) :
    ∃ q, ∀ U, BadSupport S M q U → P U := by
  classical
  let F (s : κ → F2) (v : Symp ι F2) :=
    sympSyndrome M v = s ∧ ∃ U, ¬P U ∧ v.support ⊆ U
  let q (s) := if h : ∃ v, F s v then h.choose else 0
  refine ⟨q, ?_⟩
  rintro U ⟨v, hv, hn⟩
  by_contra hu
  have hf : ∃ a, F (sympSyndrome M v) a := ⟨v, rfl, U, hu, hv⟩
  have he : F (sympSyndrome M v) (q (sympSyndrome M v)) := by
    rw [show q (sympSyndrome M v) = hf.choose from dite_eq_left hf]
    exact hf.choose_spec
  obtain ⟨he, V, ht, hw⟩ := he
  apply hn
  apply correctsErasure_iff_symp.mp (h U V hu ht)
  refine ⟨(hm.sympSyndrome_eq_iff _ _).mp he.symm,
    Symp.mem_supported_iff.mpr (coe_subset.mpr ?_)⟩
  rw [sub_eq_add_neg]
  refine (Symp.support_add_subset _ _).trans (union_subset_union hv ?_)
  rwa [Symp.support_neg]

theorem singleStage_iff_cover (hm : S.IsGeneratedBy M) :
    SingleStage S M p δ ↔ ∃ P, ObstructionCover S P ∧ EventBudget P p δ := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, bad_covers hm q, hq⟩
  rintro ⟨P, hP, he⟩
  obtain ⟨q, hq⟩ := hP.decoder hm
  refine ⟨q, fun w hw => le_trans ?_ (he w hw)⟩
  exact sum_le_sum_of_subset_of_nonneg (fun U hu =>
    mem_filter.mpr ⟨mem_univ _, hq U (mem_filter.mp hu).2⟩) (fun U _ _ => hw.nonneg U)

/-- This equivalence also removes the dependence on which
generating family was measured. -/
theorem reliable_iff_cover [Nonempty J] (hm : S.IsGeneratedBy M) (he : ε < 1) :
    Reliable S M block p ε ↔
      ∃ P, ObstructionCover S P ∧ EventBudget P p (ε / Fintype.card J) := by
  rw [reliable_iff_singleStage he, singleStage_iff_cover hm]

theorem reliable_iff_generators [Nonempty J] {κ' : Type*} {N : κ' → Pauli ι}
    (hm : S.IsGeneratedBy M) (hn : S.IsGeneratedBy N) (he : ε < 1) :
    Reliable S M block p ε ↔ Reliable S N block p ε := by
  rw [reliable_iff_cover hm he, reliable_iff_cover hn he]

end StabCode.Memory
