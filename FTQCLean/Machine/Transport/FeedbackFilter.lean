/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.FeedbackReadout
import FTQCLean.Machine.Transport.RepairLimit

/-!
# Conditional physical error filter

A code block can be heralded, output on different carriers and corrected
in a Pauli frame using all the available records. The quaternary volume
still counts the coherent span of all errors up to the chosen radius.
-/

open Finset Real KrausFamily

namespace AtomArray.Transport.PhaseNoise.Feedback

open MaskedLayer

variable {A Ω δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : B → Pauli δ} {q : ℝ} {w : ℕ}

/-- **Heralded physical repair.** With effective deficit `q`, acceptance
of the coherent `r`-filter is controlled by the volume on `min n (w*q)`
sites. Apply `BallEstimate.entropy` for the optimized exponent. -/
theorem Deficit.ball (h : Deficit K c prog ok C f q)
    (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (r : ℕ) (g : δ ↪ A) (a : A → F2) (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ)
    (x : δ → F2) :
    BallEstimate (Fintype.card δ) w r q
      (accepted K c prog ok (observe g f a F fun J => J.errorProbability C r x)) := by
  classical
  constructor
  · refine observe_le_one K c prog ok g f a F x _ ?_
    intro J
    obtain ⟨M, hM⟩ := C.exists_isBasis
    rw [errorProbability_eq J hM.isGeneratedBy, ← J.sum_syndromeLaw hM.isGeneratedBy x]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => J.syndromeLaw_nonneg ..
  intro η b hη hη' hc
  apply h hη hη' (fill g a x)
  intro ω R s _ t
  exact hc (recordMass_nonneg ..) ((atWord_visible R g (f ω) a (F ω) x s).error_ball
    (recordMass_nonneg ..) hG hw r)

end AtomArray.Transport.PhaseNoise.Feedback
