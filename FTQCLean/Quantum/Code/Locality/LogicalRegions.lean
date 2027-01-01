/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import FTQCLean.FT.Counting.Peierls.BadFamily

/-!
# Exact support criterion for simultaneous quantum recovery

A logical region is an inclusion-minimal support on which
compression of some operator to the code is nonscalar. This is
minimality of the *set*, which can be a stronger condition than
irreducibility of a particular logical Pauli.

For an arbitrary code, two allowed supports are compatible if
and only if their union avoids all logical regions. Testing all
pairs suffices even for coherent spans of the allowed errors.
-/

open Finset Matrix

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : QCode (∀ i, X i)} {S T : Finset ι}

/-- Minimal uncorrectable erasures. The empty set is never included. -/
noncomputable def logicalRegions (Q : QCode (∀ i, X i)) : BadFamily ι := by
  classical
  exact univ.filter fun S => ¬ Q.Detects (supportedOperators X S) ∧
    ∀ T, T ⊂ S → Q.Detects (supportedOperators X T)

theorem mem_logicalRegions :
    S ∈ Q.logicalRegions ↔ ¬ Q.Detects (supportedOperators X S) ∧
      ∀ T, T ⊂ S → Q.Detects (supportedOperators X T) := by
  classical
  simp only [logicalRegions, mem_filter, mem_univ, true_and]

theorem detects_iff_avoiding :
    Q.Detects (supportedOperators X S) ↔ Q.logicalRegions.Avoiding S := by
  classical
  constructor
  · exact fun h T ht hs => (mem_logicalRegions.mp ht).1
      (h.mono (fun _ he => supportedOperators_mono hs he))
  · intro ha
    by_contra hn
    let R := S.powerset.filter fun T => ¬ Q.Detects (supportedOperators X T)
    obtain ⟨T, ht, hm⟩ := exists_min_image R card
      ⟨S, mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), hn⟩⟩
    obtain ⟨hs, hn⟩ := mem_filter.1 ht
    have hts := mem_powerset.1 hs
    refine ha T (mem_logicalRegions.mpr ⟨hn, ?_⟩) hts
    intro U hu
    by_contra hn'
    exact (card_lt_card hu).not_ge
      (hm U (mem_filter.2 ⟨mem_powerset.2 (hu.1.trans hts), hn'⟩))

/-- To test an entire union it suffices to test products across it.
Overlapping sites can all be assigned to the first factor. -/
theorem detects_union_iff :
    Q.Detects (supportedOperators X (S ∪ T)) ↔
      ∀ A ∈ supportedOperators X S, ∀ B ∈ supportedOperators X T, A * B ∈ Q.detectable := by
  constructor
  · intro h A hA B hB
    exact h ((Matrix.IsSupportedOn.mono hA subset_union_left).mul
      (Matrix.IsSupportedOn.mono hB subset_union_right))
  · intro h
    change Subalgebra.toSubmodule (supportedOperators X (S ∪ T)).toSubalgebra ≤ Q.detectable
    rw [supportedOperators_eq_span_piKron, Submodule.span_le]
    rintro _ ⟨M, rfl⟩
    let L (R : Finset ι) := piKron (fun i => if i ∈ R then M i else 1)
    have he : L (S ∪ T) = L S * L (T \ S) := by
      unfold L
      rw [piKron_mul]
      refine congrArg piKron (funext fun i => ?_)
      by_cases hi : i ∈ S <;> simp [hi]
    change L (S ∪ T) ∈ Q.detectable
    rw [he]
    exact h _ (isSupportedOn_piKron_ite S M) _
      ((isSupportedOn_piKron_ite (T \ S) M).mono sdiff_subset)

/-- All errors whose support lies in one allowed region. -/
def regionErrors (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (R : Set (Finset ι)) : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  {E | ∃ S ∈ R, E.IsSupportedOn S}

/-- **Exact support criterion for a single common recovery.** -/
theorem corrects_regions_iff (R : Set (Finset ι)) :
    Q.Corrects (regionErrors X R) ↔
      ∀ S ∈ R, ∀ T ∈ R, Q.logicalRegions.Avoiding (S ∪ T) := by
  constructor
  · intro h S hs T ht
    apply detects_iff_avoiding.mp
    apply detects_union_iff.mpr
    intro A ha B hb
    simpa only [conjTranspose_conjTranspose] using
      h Aᴴ ⟨S, hs, Matrix.IsSupportedOn.conjTranspose ha⟩ B ⟨T, ht, hb⟩
  · rintro h A ⟨S, hs, ha⟩ B ⟨T, ht, hb⟩
    exact detects_union_iff.mp (detects_iff_avoiding.mpr (h S hs T ht)) _ ha.conjTranspose _ hb

end QCode
