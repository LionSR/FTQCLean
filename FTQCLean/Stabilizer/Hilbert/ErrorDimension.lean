/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorLoops
import FTQCLean.Stabilizer.Hilbert.Decoder
import FTQCLean.Stabilizer.Hilbert.LoopConverse

/-!
# Logical dimension of the coherent error space

The protected dimension of the span of all weight-`e` errors against
weight-`q` transitions is determined by short normalizer elements.
If the checks have weight at most `2*e + q` and `q ≥ 1`, the result
is exact, including above the correction radius and for degenerate codes.

The error space is the range of Gottesman's filter (Definition 10.7,
*Surviving as a Quantum Computer in a Classical World*, p. 166).
-/

open Pauli Symp Module

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {G : κ → Pauli ι}
    {q e m d K : ℕ}

theorem ebitNum_dual_hat (S : StabCode ι) : ebitNum (dual S.hat) = S.numLogical := by
  have h := finrank_eq_radical_add_two_mul_ebitNum (dual S.hat)
  rw [radical_dual, radical_eq_self_iff.2 S.isIsotropic_hat, S.finrank_dual_hat] at h
  have he := S.rank_add_numLogical
  rw [rank] at he
  omega

/-- It suffices for a generating family to fit the short-weight budget. -/
theorem IsGeneratedBy.hat_le_shortNormalizer (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).weight ≤ m) : S.hat ≤ S.shortNormalizer m := by
  rw [hG.hat_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨G i, S.le_normalizer (hG.mem i), hw i, rfl⟩

variable [DecidableEq ι]

/-- An upper bound on the binary space of closed walks gives a lower
bound on protected dimension. Only the Pauli classes matter. -/
theorem IsGeneratedBy.protects_band_of_le [Finite κ] (hG : S.IsGeneratedBy G)
    {A : Finset (κ → F2)} {L : Submodule F2 (Symp ι F2)} (hs : S.hat ≤ L)
    (hl : ∀ s ∈ A, loopSpace G A q s ≤ L) :
    (syndromeBand G A).Protects q (2 ^ ebitNum (dual L)) := by
  apply protects_of_loopSpace hG.isHermitian hG.commute
  intro s h _
  exact ⟨dual L, fun _ hp => hG.syndrome_eq_zero_iff.2
    (mem_normalizer_iff_toSymp.2 (dual_le_dual hs hp)), dual_le_dual (hl s h), le_rfl⟩

theorem IsGeneratedBy.errorSpace_eq_band [Fintype κ] (hG : S.IsGeneratedBy G) (e : ℕ) :
    S.errorSpace e = syndromeBand G (errorSyndromes G e) := by
  rw [hG.errorSpace_eq, syndromeBand]
  simp only [mem_errorSyndromes, Set.mem_ofPred_eq]

/-- The full error ball can be replaced by any subset of the represented
syndromes, such as a list of flags accepted by a decoder. -/
theorem IsGeneratedBy.protects_of_shortNormalizer [Fintype κ] (hG : S.IsGeneratedBy G)
    {A : Finset (κ → F2)} (ha : A ⊆ errorSyndromes G e)
    {L : Submodule F2 (Symp ι F2)} (hs : S.hat ≤ L) (hl : S.shortNormalizer (2 * e + q) ≤ L) :
    (syndromeBand G A).Protects q (2 ^ ebitNum (dual L)) :=
  hG.protects_band_of_le hs fun _ h => (hG.loopSpace_le_shortNormalizer ha h).trans hl

/-- **Full logical protection of a noisy output.** Up to `e` arbitrary
output errors consume at most `2*e` units of the distance budget. -/
theorem DistGE.protects_errorSpace (h : S.DistGE d) (he : 2 * e + q < d) :
    (S.errorSpace e).Protects q (2 ^ S.numLogical) := by
  obtain ⟨G, hG⟩ := S.exists_isBasis
  have hg := hG.isGeneratedBy
  rw [hg.errorSpace_eq_band, ← S.ebitNum_dual_hat]
  exact hg.protects_of_shortNormalizer (Finset.Subset.refl _) le_rfl (h.shortNormalizer_le_hat he)

/-- **Exact protected dimension of the noisy output.** The minimum
invariant dimension is a power of two determined by the centralizer
of the short normalizer span. The hypothesis on the check space holds
in particular for checks of weight at most `2*e + q`. -/
theorem protects_errorSpace_iff (hq : 0 < q) (hw : S.hat ≤ S.shortNormalizer (2 * e + q)) :
    (S.errorSpace e).Protects q K ↔ K ≤ 2 ^ ebitNum (dual (S.shortNormalizer (2 * e + q))) := by
  obtain ⟨G, hG⟩ := S.exists_isBasis
  have hg := hG.isGeneratedBy
  rw [hg.errorSpace_eq_band]
  constructor
  · intro hk
    have h0 := (containsBall_errorSyndromes G e).mem
    have hn : syndromeSpace G 0 ≠ ⊥ := by rw [hg.syndromeSpace_zero]; exact S.codeSpace_ne_bot
    rw [← hg.loopSpace_errorSyndromes hq h0]
    exact le_of_protects_band hg.isHermitian hg.commute hk h0 hn
  · intro hk
    have h := hg.protects_of_shortNormalizer (q := q) (e := e) (Finset.Subset.refl _) hw le_rfl
    exact ⟨h.commute, fun V hv hn hi => hk.trans (h.dim V hv hn hi)⟩

end StabCode
