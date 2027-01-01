/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.Check
import FTQCLean.FT.Erasure.GroupLoss.Rate

/-!
# Affine leakage bounds with different trigger and atom loss rates

The check survival probabilities are computed at the trigger rate p.
The capacity term is determined by the mean site loss probability ρ.
These need not coincide when several triggers share a physical site.
-/

open Finset GroupLoss

namespace HazardLoss

/-- Sparse-check ceiling for overlapping hazards. Here γ counts triggers
per site, w counts triggers per check and a bounds the number of Pauli
bits per trigger. The loss comparison uses the conditional bound η. -/
noncomputable def ceiling (p ρ η : ℝ) (w a t : ℕ) (γ : ℝ) : ℝ :=
  lineCeiling p (1 - η) w a t γ - 2 * (ρ - p) / lineSlope p (1 - η) w a t

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  (H : β → Finset ι) {S : StabCode ι}

/-- A rate excess forces linear leakage. The check family may be
redundant. The parameter ρ may be any lower bound on mean site loss. -/
theorem meanLogical_ge_rate {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w a : ℕ}
    (hw : ∀ i, (touching H (Symp.support (M i).toSymp)).card ≤ w)
    (ha : ∀ j, 2 * (H j).card ≤ a)
    {Q : ErasurePairing (lost H) (faultWeight (fun _ => p))} {η : ℝ}
    (hq : Q.MarginalLE η) (hη : 0 < η) (hη' : η ≤ 1)
    {ρ : ℝ} (hρ : ρ * Fintype.card ι ≤ ∑ i, rate H (fun _ => p) i)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β)
    {t : ℕ} {ε : ℝ}
    (hgap : (ceiling p ρ η w a t γ + ε) * Fintype.card ι ≤ S.numLogical) :
    lineSlope p (1 - η) w a t * ε * Fintype.card ι ≤
      PatternLoss.meanLogical (lost H) S (faultWeight (fun _ => p)) := by
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  have h := meanLogical_ge_checkFloor H S hM hp hp' hw ha hq hη' t
  have hs := lineSlope_pos hp hp' (sub_nonneg.2 hη') (sub_lt_self 1 hη) w a t
  have he := line_identity hs hk hγ
  unfold ceiling at hgap
  have hv := mul_le_mul_of_nonneg_left hgap hs.le
  have hr := mul_div_cancel₀ (2 * (ρ - p)) hs.ne'
  linarith only [h, he, hρ, hv, congrArg (· * (Fintype.card ι : ℝ)) hr]

end HazardLoss
