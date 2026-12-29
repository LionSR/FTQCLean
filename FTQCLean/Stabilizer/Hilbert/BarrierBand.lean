/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LogicalBarrier
import FTQCLean.Stabilizer.Hilbert.ErrorDimension

/-!
# Residual logical dimension throughout a low-energy window

Every connected component of an accepted set of syndromes can use
a separate origin. Translate each walk to that origin, then refine
each jump of weight at most `q` from its two endpoints. With check
degree `δ`, this increases the height by at most `δ * (q / 2)`
using integer division. A window of radius `a` has diameter at most
`2*a`, independent of its center and number of components.

For the related construction preserving the full logical subsystem
see Wei, Han, Li and Liu, arXiv:2609.40220, Lemma 20.
-/

open Pauli Finset Symp

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} {G : κ → Pauli ι} {A : Finset (κ → F2)} {z : κ → F2}
    {a b q r δ K : ℕ}

/-- Each component can be centered separately, with a witness walk
from each starting syndrome to the chosen center. -/
theorem IsGeneratedBy.protects_of_eccentricity (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hc : ∀ s ∈ A, syndromeSpace G s ≠ ⊥ → ∃ t P, SyndromeWalk G A q s P t ∧
      ∀ u ∈ A, ∀ F, SyndromeWalk G A q t F u → hammingDist t u + δ * (q / 2) ≤ b) :
    (syndromeBand G A).Protects q (2 ^ S.barrierQubits G b) := by
  refine hG.protects_band_of_le le_sup_left ?_
  intro s hs hn
  obtain ⟨_, _, h, hh⟩ := hc s hs hn
  exact (h.loopSpace_le_energyWindow hδ hh).trans le_sup_right

/-- **Protection throughout a possibly disconnected energy window.**
Any sublist of the window is allowed. The prescribed sign pattern can
even be incompatible with the checks. -/
theorem IsGeneratedBy.protects_energyWindow (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (ha : A ⊆ energyWindow z a)
    (hb : 2 * a + δ * (q / 2) ≤ b) :
    (syndromeBand G A).Protects q (2 ^ S.barrierQubits G b) := by
  refine hG.protects_of_eccentricity hδ fun s hs _ => ⟨s, 1, .refl, ?_⟩
  intro u hu _ _
  have ht := hammingDist_triangle_left s u z
  have h₁ := mem_energyWindow.1 (ha hs)
  have h₂ := mem_energyWindow.1 (ha hu)
  omega

/-- The walks at the ground syndrome give a matching upper bound with
the barrier evaluated at the actual window height. It suffices to fit
each check by approaching a central jump from both ends. -/
theorem IsGeneratedBy.le_of_protects_energyWindow (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hq : 0 < q)
    (hw : ∀ j, (G j).weight ≤ 2 * r + q) (hr : δ * r ≤ a)
    (h : (syndromeBand G (energyWindow 0 a)).Protects q K) :
    K ≤ 2 ^ S.barrierQubits G a := by
  have hc : ContainsBall G (energyWindow 0 a) 0 r :=
    containsBall_energyWindow hδ (by simpa using hr)
  have hl : S.hat ⊔ loopSpace G (energyWindow 0 a) 1 0 ≤ loopSpace G (energyWindow 0 a) q 0 := by
    refine sup_le ?_ ?_
    · rw [hG.hat_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (SyndromeWalk.bridge hq hc hc (hw i)
        (by rw [zero_add, hG.syndrome_eq_zero_iff]; exact S.le_normalizer (hG.mem i))).mem_loopSpace
    · rintro _ ⟨P, hp, rfl⟩
      exact (hp.mono (Subset.refl _) hq).mem_loopSpace
  have hn : syndromeSpace G 0 ≠ ⊥ := by rw [hG.syndromeSpace_zero]; exact S.codeSpace_ne_bot
  exact (le_of_protects_band hG.isHermitian hG.commute h hc.mem hn).trans
    (Nat.pow_le_pow_right (by decide) (ebitNum_mono (dual_le_dual hl)))

/-- **Exact barrier interpretation.** If every populated syndrome is
reachable by single-site errors and the window contains the paths for
the checks, the protected dimension at weight one is exact. -/
theorem IsGeneratedBy.protects_energyWindow_iff_of_connected (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hw : ∀ j, (G j).weight ≤ 2 * r + 1) (hr : δ * r ≤ a)
    (hc : ∀ s ∈ energyWindow 0 a, syndromeSpace G s ≠ ⊥ →
      ∃ P, SyndromeWalk G (energyWindow 0 a) 1 0 P s) :
    (syndromeBand G (energyWindow 0 a)).Protects 1 K ↔ K ≤ 2 ^ S.barrierQubits G a := by
  refine ⟨hG.le_of_protects_energyWindow hδ Nat.one_pos hw hr, fun hk => ?_⟩
  have hp : (syndromeBand G (energyWindow 0 a)).Protects 1 (2 ^ S.barrierQubits G a) := by
    refine hG.protects_of_eccentricity hδ fun s hs hn => ?_
    obtain ⟨P, h⟩ := hc s hs hn
    exact ⟨0, _, h.reverse, fun _ hu _ _ => by simpa using mem_energyWindow.1 hu⟩
  exact ⟨hp.commute, fun V hv hn hi => hk.trans (hp.dim V hv hn hi)⟩

end StabCode
