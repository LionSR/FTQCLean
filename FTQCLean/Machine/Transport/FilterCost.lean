/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CoherentLength
import FTQCLean.Machine.Transport.SpatialCost
import FTQCLean.Machine.Transport.RepairLimit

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
    obtain ⟨w, hw⟩ := exists_nat_gt (n / q)
    have he : min n (↑(max w (Fintype.card δ)) * q) = n := by
      refine min_eq_left (((div_lt_iff₀ hq).mp hw).le.trans ?_)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) hq.le
    have hW : ∀ i, (G i).support.card ≤ max w (Fintype.card δ) :=
      fun _ => (card_le_univ _).trans (le_max_right ..)
    have hh := H.error_entropy hq.le hG.isGeneratedBy hW g a F x (r := r) (by rw [he]; exact hr)
    dsimp only at hh
    rw [he] at hh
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
  let n : ℝ := Fintype.card δ
  let k : ℝ := C.numLogical
  let q := k * d / (4 * n)
  have hk' : 0 < k := Nat.cast_pos.mpr hk
  have hd₀ : 0 < d := by omega
  have hkn : k ≤ n := Nat.cast_le.mpr (by have := C.rank_add_numLogical; omega)
  have hn := hk'.trans_le hkn
  have hdn : (d : ℝ) ≤ n := by
    apply Nat.cast_le.mpr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd₀.ne'
    have := StabCode.singleton_bound hk hd
    omega
  have hq : 0 < q := by unfold q; positivity
  have hqn : q ≤ n := by
    rw [show q = k * d / (4 * n) from rfl, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul hkn hdn (by positivity) hn.le, sq_nonneg n]
  have H := ((SiteLaw.movingOnly A hT).independentSplit params).distance_deficit
    (f := f) ((SiteLaw.movingOnly_exposes hT).power_bounded hT hm hu he)
    (by unfold coherentLength; positivity) hrun hp hsep hd hd' hk
    (by positivity) (by change k / 2 ≤ k; linarith) hbudget
  have H' : CheckDeficit C f (evolve (SiteLaw.movingOnly A hT).independent params c σ) q := by
    convert H using 1
    unfold q k n
    ring
  obtain ⟨G, hG⟩ := C.exists_isBasis
  have hw : ∀ i, (G i).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
  have hr' : r * log (12 * n / q) ≤ q / 6 := by
    rw [show 12 * n / q = 48 * n ^ 2 / (k * d) by unfold q; field_simp; ring,
      show q / 6 = k * d / (24 * n) by unfold q; ring]
    exact hr
  refine (H'.repair hq hG.isGeneratedBy hw g a F x ?_).trans_eq ?_
  · exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (max_le hqn (min_le_left ..)) (by norm_num)) hq.le)) (Nat.cast_nonneg _)).trans hr'
  change exp (-(q / 4)) = exp (-(k * d / (16 * n)))
  unfold q
  congr 1
  ring

end AtomArray.Transport.PhaseNoise
