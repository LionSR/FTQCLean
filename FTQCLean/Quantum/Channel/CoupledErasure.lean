/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErasureOverlap
import FTQCLean.FT.Erasure.PatternChannel

/-!
# Coherent information of paired erasure laws

An erasure law need not be a product over sites. It suffices to bound
the number of common survivors in two coupled copies. The encoder may be
any trace-preserving quantum channel. No stabilizer structure is used.

This extends the pairing argument for the memoryless erasure channel
in ErasureConverse. Hidden trigger outcomes yielding the same physical
loss flags are summed before applying the entropy identity.
-/

open Finset Real Capacity
open IndependentNoise (blockExt)

namespace PatternLoss

variable {Ω ι α : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] (loss : Ω → Finset ι)

/-- Probability of observing exactly the erasure flags E. -/
noncomputable def weight (w : Ω → ℝ) (E : Finset ι) : ℝ :=
  ∑ a with loss a = E, w a

theorem sum_weight (w : Ω → ℝ) (f : Finset ι → ℝ) :
    ∑ E, weight loss w E * f E = ∑ a, w a * f (loss a) := by
  rw [← sum_fiberwise univ loss (fun a => w a * f (loss a))]
  refine sum_congr rfl fun E _ => ?_
  rw [weight, sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]

/-- The output only distinguishes the physical loss flags. -/
theorem channel_map_weight {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (channel loss w).map =
      ∑ E, (weight loss w E : ℂ) • (flaggedErasure (α := α) E).map := by
  rw [channel_map loss hw, ← sum_fiberwise univ loss (fun a =>
    (w a : ℂ) • (flaggedErasure (α := α) (loss a)).map)]
  refine sum_congr rfl fun E _ => ?_
  rw [weight, Complex.ofReal_sum, sum_smul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]

variable {n M : ℕ} [NeZero M] {loss : Ω → Finset (Fin n)} {w : Ω → ℝ}
  {b : ℝ} (Q : ErasurePairing loss w) (hw : ∀ a, 0 ≤ w a) (hn : ∑ a, w a = 1)

include hw in
/-- Coherent information is bounded by a dual certificate on the
number of common survivors. -/
theorem CommonBound.coherent_le (h : CommonBound loss w b)
    {enc : KrausFamily (Fin M) (Fin n → α)} (he : enc.IsTP) :
    -refCondEntropy (blockExt (channel loss w).map (Fin M)
        (blockExt enc.map (Fin M) (maxEntState (Fin M)))) ≤
      b * Real.log (Fintype.card α) := by
  have hpos (E) : 0 ≤ weight loss w E := sum_nonneg fun a _ => hw a
  rw [neg_refCondEntropy_flagged_eq hpos (channel_map_weight loss hw) he, sum_weight]
  exact h (erasureCoherent (codeVector enc)) _
    (log_natCast_nonneg _)
    (erasureCoherent_add_le_union (norm_codeVector enc he))

include hw hn in
/-- **Finite operational converse with overlapping losses.** -/
theorem CommonBound.log_le [Nonempty α] (h : CommonBound loss w b)
    {enc : KrausFamily (Fin M) (Fin n → α)}
    {dec : KrausFamily (Fin n → Option α) (Fin M)} (he : enc.IsTP) (hd : dec.IsTP) :
    (1 - 2 * √(1 - fidelity loss w enc dec)) * Real.log M ≤
      b * Real.log (Fintype.card α) + 3 := by
  have h₀ := log_le_of_channel (channel_isTP loss hw hn) he hd
  have h₁ := h.coherent_le hw he
  unfold fidelity
  linarith only [h₀, h₁]

include Q hw hn in
/-- **Coherent-information converse for a disjoint pairing.** Neither
independence nor identical per-site marginals are required. -/
theorem coherent_le {enc : KrausFamily (Fin M) (Fin n → α)} (he : enc.IsTP) :
    -refCondEntropy (blockExt (channel loss w).map (Fin M)
        (blockExt enc.map (Fin M) (maxEntState (Fin M)))) ≤
      (n - 2 * ∑ a, w a * (loss a).card) * Real.log (Fintype.card α) := by
  simpa only [Fintype.card_fin] using (Q.commonBound hn).coherent_le hw he

include Q hw hn in
/-- **Operational converse.** An arbitrary quantum encoder of dimension M
and any decoder pay for twice the expected number of erased sites. -/
theorem log_le [Nonempty α] {enc : KrausFamily (Fin M) (Fin n → α)}
    {dec : KrausFamily (Fin n → Option α) (Fin M)} (he : enc.IsTP) (hd : dec.IsTP) :
    (1 - 2 * √(1 - fidelity loss w enc dec)) * Real.log M ≤
      (n - 2 * ∑ a, w a * (loss a).card) * Real.log (Fintype.card α) + 3 := by
  simpa only [Fintype.card_fin] using (Q.commonBound hn).log_le hw hn he hd

end PatternLoss
