/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckEntropy

/-!
# The three-quarter law for high-rate one-error correction

A generating family of `r ∼ log₂ n` checks for a distance-three
stabilizer has average weight `(3/4 + o(1)) n`, even with degeneracy
and redundant checks. In fact the mean *absolute deviation* from
`3n/4` is `o(n)`. Conversely the maximum weight can be kept at
`(3/4 + o(1)) n` by a basis change in the very same stabilizer.
-/

open Finset Filter Real Topology

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {M : κ → Pauli ι}

/-- A bound in terms of just the number of sites and the number
of rows. In particular it does not require computing the rank. -/
theorem IsGeneratedBy.deviation_ratio (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hr : 0 < Fintype.card κ) (hn : 2 * Fintype.card κ ≤ Fintype.card ι) :
    (∑ j, |3 * (Fintype.card ι : ℝ) - 4 * (M j).weight|) /
      (Fintype.card ι * (Fintype.card κ : ℝ)) ≤
    4 * √(2 * (log 2 - log (Fintype.card ι) / Fintype.card κ)) +
      3 * ((Fintype.card κ : ℝ) / Fintype.card ι) + 1 / Fintype.card ι := by
  have h₁ := hM.rank_le_card
  have h₂ := S.rank_add_numLogical
  have hn' : 0 < Fintype.card ι := by omega
  have hx : (Fintype.card ι : ℝ) ≤ 3 * S.numLogical + 1 :=
    by exact_mod_cast (show Fintype.card ι ≤ 3 * S.numLogical + 1 by omega)
  have hy : 3 * (S.numLogical : ℝ) + 1 ≤ 4 * Fintype.card ι :=
    by exact_mod_cast (show 3 * S.numLogical + 1 ≤ 4 * Fintype.card ι by omega)
  have hz : (S.rank : ℝ) ≤ Fintype.card κ := by exact_mod_cast h₁
  let n : ℝ := Fintype.card ι
  let r : ℝ := Fintype.card κ
  have hr' : 0 < r := by unfold r; positivity
  have hv : 2 * r * (r * log 2 - log n) = r ^ 2 * (2 * (log 2 - log n / r)) := by
    field_simp
  have he : (∑ j, |3 * n - 4 * (M j).weight|) ≤
      (4 * n) * √(2 * r * (r * log 2 - log n)) + r * (3 * r + 1) := by
    refine (hM.abs_deviation hd).trans ?_
    have hl := log_le_log (by positivity) hx
    unfold n r
    gcongr
  rw [hv, sqrt_mul (sq_nonneg r), sqrt_sq hr'.le] at he
  refine (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_
  unfold n r
  field_simp
  ring

variable {α : Type*} {l : Filter α} {N R : α → ℕ}

/-- Site counts and row counts in the Hamming-optimal scaling. -/
structure NearHamming (l : Filter α) (N R : α → ℕ) : Prop where
  growth : Tendsto N l atTop
  rows : Tendsto (fun i => (R i : ℝ) / log (N i)) l (𝓝 (1 / log 2))

namespace NearHamming

theorem sites (h : NearHamming l N R) : Tendsto (fun i => (N i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.growth

theorem checks (h : NearHamming l N R) : Tendsto (fun i => (R i : ℝ)) l atTop := by
  have hl := tendsto_log_atTop.comp h.sites
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  refine (hl.atTop_mul_pos (by positivity) h.rows).congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  exact mul_div_cancel₀ _ hi.ne'

theorem fraction (h : NearHamming l N R) :
    Tendsto (fun i => (R i : ℝ) / N i) l (𝓝 0) := by
  have hl := tendsto_log_atTop.comp h.sites
  have ht := h.rows.mul (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.sites)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_div_cancel₀ hi.ne'

theorem deviation (h : NearHamming l N R) :
    Tendsto (fun i => 4 * √(2 * (log 2 - log (N i) / R i)) +
      3 * ((R i : ℝ) / N i) + 1 / N i) l (𝓝 0) := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have hs := h.rows.inv₀ (by positivity)
  simp only [inv_div, div_one] at hs
  have hh := ((((hs.const_sub (log 2)).const_mul 2).sqrt.const_mul 4).add
    (h.fraction.const_mul 3)).add (h.sites.const_div_atTop 1)
  simpa using hh

theorem sparse (h : NearHamming l N R) :
    ∀ᶠ i in l, 0 < R i ∧ 2 * R i ≤ N i := by
  filter_upwards [h.fraction.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    h.sites.eventually (eventually_gt_atTop 0),
    h.checks.eventually (eventually_gt_atTop 0)] with i hf hn hr
  rw [div_lt_div_iff₀ hn (by norm_num), one_mul, mul_comm] at hf
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hf.le⟩

/-- **Peak cost.** Asymptotically one can cap every row at any
fraction above three quarters, keeping the code itself fixed. -/
theorem light_basis (h : NearHamming l N R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ S : StabCode (Fin (N i)), S.DistGE 3 → S.rank ≤ R i →
      ∃ M : Fin S.rank → Pauli (Fin (N i)), S.IsBasis M ∧
        ∀ j, ((M j).weight : ℝ) ≤ (3 / 4 + ε) * N i := by
  have hh := h.fraction.add (h.sites.const_div_atTop 1)
  rw [add_zero] at hh
  filter_upwards [hh.eventually_lt_const (show 0 < 4 * ε by positivity),
    h.sites.eventually (eventually_gt_atTop 0)] with i hi hn
  rw [← add_div, div_lt_iff₀ hn] at hi
  intro S hd hr
  obtain ⟨M, hM, hw⟩ := exists_light_basis_all hd
  refine ⟨M, hM, fun j => ?_⟩
  have hv := hw j
  rw [Fintype.card_fin] at hv
  rify at hv hr
  linarith

variable {I K : α → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (K i)]
  {C : ∀ i, StabCode (I i)} {G : ∀ i, K i → Pauli (I i)}

/-- **Three-quarter law, strong form.** The sum of absolute row
deviations from `3n/4` is `o(nr)` in *every* high-rate presentation
with asymptotically optimal row count. No purity assumption. -/
theorem abs_deviation
    (h : NearHamming l (fun i => Fintype.card (I i)) (fun i => Fintype.card (K i)))
    (hg : ∀ᶠ i in l, (C i).IsGeneratedBy (G i) ∧ (C i).DistGE 3) :
    Tendsto (fun i => (∑ j, |3 * (Fintype.card (I i) : ℝ) - 4 * (G i j).weight|) /
      (Fintype.card (I i) * (Fintype.card (K i) : ℝ))) l (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' h.deviation (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hg, h.sparse] with i hi hb
  exact hi.1.deviation_ratio hi.2 hb.1 hb.2

/-- **Three-quarter law.** The leading coefficient of the total
incidence cost is `3/4`, including for redundant lists with
`r ∼ log₂ n`. -/
theorem incidence_density
    (h : NearHamming l (fun i => Fintype.card (I i)) (fun i => Fintype.card (K i)))
    (hg : ∀ᶠ i in l, (C i).IsGeneratedBy (G i) ∧ (C i).DistGE 3) :
    Tendsto (fun i => ((∑ j, (G i j).weight : ℕ) : ℝ) /
      (Fintype.card (I i) * (Fintype.card (K i) : ℝ))) l (𝓝 (3 / 4)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (h.abs_deviation hg).div_const 4
  rw [zero_div] at ht
  refine tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h.sparse] with i hi
  have hr := hi.1
  have hn : 0 < Fintype.card (I i) := by have := hi.2; omega
  have hh := abs_sum_le_sum_abs (fun j => 3 * (Fintype.card (I i) : ℝ) - 4 * (G i j).weight) univ
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hh
  rw [Real.norm_eq_abs, abs_sub_comm, Nat.cast_sum]
  refine le_trans ?_ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh
    (by positivity)) (by norm_num : (0 : ℝ) ≤ 4))
  apply le_of_eq
  conv_rhs =>
    rw [← abs_of_nonneg (show 0 ≤ (Fintype.card (I i) : ℝ) * Fintype.card (K i) by positivity),
      ← abs_div, ← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_div]
  congr 1
  field_simp
  ring

end NearHamming

end StabCode
