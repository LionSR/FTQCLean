/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.CoherentLength
import FTQCLean.Machine.Transport.Spatial.SpatialCost
import FTQCLean.Machine.Transport.Pricing.RepairLimit

/-!
# Physical repair versus resources of the moving array

The bounds are independent of the choice of generators. They hold for
every computational input, even after an arbitrary Pauli correction based
on the record and all the final outside bits. Passing the filter means
lying in the span of *all* weight-at-most-`r` Pauli translates of the code.
No specific error pattern, syndrome measurement or decoding map is fixed.
-/

open Real Finset

namespace AtomArray.Transport.PhaseNoise

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : Conf A → PhaseNoise A} {κ : SiteLaw A} {D y z T₂ : ℝ}
  {C : StabCode δ} {d r u v e : ℕ}

/-- **Spatial resource lower bound from coherent output quality.**
If a radius-`r` filter accepts with probability at least `exp (-z)`,
the cost can fall below `k² d` only by paying in entropy or log probability.
Writing `n` for the block length, take `y = sqrt (spatialCost / d)`. -/
theorem SiteLaw.Split.filter_tradeoff (K : κ.Split ν params)
    (hlk : κ.BoundedLinks params c D σ) (hD : 0 ≤ D)
    (hrun : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hy : 0 ≤ y) (hbudget : spatialCost params D σ (Fintype.card δ) ≤ y ^ 2 * d)
    (hr : 4 * (r : ℝ) ≤ 3 * Fintype.card δ)
    (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2)
    (hpass : exp (-z) ≤ evolve ν params c σ (errorTest C r g f a F x)) :
    let n : ℝ := Fintype.card δ
    ((C.numLogical : ℝ) - y) * d * log 2 ≤ 2 * n * (n * qaryEntropy 4 (r / n) + z) := by
  intro n
  have hn : 0 < n := by
    have ht := C.rank_add_numLogical
    unfold n
    exact_mod_cast (show 0 < Fintype.card δ by omega)
  by_cases hky : y < (C.numLogical : ℝ)
  · let q := ((C.numLogical : ℝ) - y) * d / (2 * n)
    have hq : 0 < q := by
      have hd₀ : 0 < d := by omega
      unfold q
      exact div_pos (mul_pos (sub_pos.mpr hky) (by positivity)) (by positivity)
    have H : CheckDeficit C f (evolve ν params c σ) q :=
      K.distance_deficit hlk hD hrun hp hsep hd hd' hk hy hky.le hbudget
    obtain ⟨G, hG⟩ := C.exists_isBasis
    have hW : ∀ i, (G i).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
    have hh := (H.ball hG.isGeneratedBy hW r g a F x).entropy hq.le (min_le_left ..) hr
    have ht := exp_le_exp.mp (hpass.trans hh)
    have hb : q * log 2 ≤ n * qaryEntropy 4 (r / n) + z := by linarith only [ht]
    unfold q at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (2 * n)] at hb
    exact hb
  have hz : 0 ≤ z := by
    have hu := exp_le_one_iff.mp (hpass.trans (evolve_error_le_one ..))
    exact neg_nonpos.mp hu
  have hr' : (r : ℝ) / n ≤ 1 :=
    (div_le_one hn).mpr (by change 4 * (r : ℝ) ≤ 3 * n at hr; linarith)
  have hh := qaryEntropy_nonneg (q := 4) (by positivity) hr'
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hky)) (Nat.cast_nonneg _))
    (log_nonneg (by norm_num))).trans (by positivity)

/-- **Moving atoms with perfect stationary memory.** If either the gate
or joint gate-pulse budget is below threshold, then with probability
at least `1 - exp (-k d / (16 n))` the output fails even the coherent
radius-`r` filter for `r log (48 n² / (k d)) ≤ k d / (24 n)`.
For good codes this excludes a linear radius with exponentially high
confidence, without any sparsity or bounded-degree hypothesis. -/
theorem moving_only_repair (hT : 0 < T₂)
    (hrun : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hbudget : spatialCost params (coherentLength u v e T₂) σ (Fintype.card δ) ≤
      (C.numLogical / (2 : ℝ)) ^ 2 * d)
    (hr : r * log (48 * (Fintype.card δ : ℝ) ^ 2 / (C.numLogical * (d : ℝ))) ≤
      C.numLogical * (d : ℝ) / (24 * Fintype.card δ))
    (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2) :
    evolve (SiteLaw.movingOnly A hT).independent params c σ (errorTest C r g f a F x) ≤
      exp (-(C.numLogical * (d : ℝ) / (16 * Fintype.card δ))) := by
  have H := ((SiteLaw.movingOnly A hT).independentSplit params).distance_deficit
    (f := f) ((SiteLaw.movingOnly_exposes hT).power_bounded hT hm hu he)
    (by unfold coherentLength; positivity) hrun hp hsep hd hd' hk
    (by positivity) (half_le_self (Nat.cast_nonneg _)) hbudget
  obtain ⟨G, hG⟩ := C.exists_isBasis
  have hw : ∀ i, (G i).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
  have hh := (H.ball hG.isGeneratedBy hw r g a F x).distance_cost hd hd' hk
    (by norm_num : (1 : ℝ) ≤ 4) (by ring) (by norm_num; exact hr)
  norm_num at hh ⊢
  exact hh

end AtomArray.Transport.PhaseNoise
