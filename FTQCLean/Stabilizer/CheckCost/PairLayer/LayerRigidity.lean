/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.EntropyProfile

/-!
# Rigidity of economical one-error readout

Three costs must be small on *every* nearly optimal design at
logarithmic redundancy. These are the unused rank, the gates left
over after extracting any basis, and the quadratic deviation of
the surviving check weights. No purity hypothesis is needed.
-/

open Finset Filter Topology Real

noncomputable section

namespace StabCode

variable {n g r : ℕ} {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)} {p : ℝ}

/-- Rank, extra gates and row dispersion, all in check units.
The denominator uses the free register of logical size. -/
def layoutLoss (p : ℝ) (r g : ℕ) (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)) : ℝ :=
  let K := 3 * (S.numLogical : ℝ) + 1
  ((r - S.rank : ℕ) : ℝ) +
    2 * ((g - ∑ j, (M j).weight : ℕ) : ℝ) / K +
    ∑ j, (2 * (M j).weight / K - p) ^ 2

theorem layoutLoss_nonneg (p : ℝ) (r g : ℕ) (S : StabCode (Fin n))
    (M : Fin S.rank → Pauli (Fin n)) : 0 ≤ layoutLoss p r g S M := by
  unfold layoutLoss
  dsimp only
  positivity

/-- Coefficient in the finite stability estimate. -/
def rigidity (p : ℝ) := min 2 (min (negLogit p / 2) (-log (1 - p)))

theorem rigidity_pos (hp : 0 < p) (hp' : p < 1 / 2) : 0 < rigidity p :=
  lt_min (by norm_num) (lt_min (half_pos (negLogit_pos hp hp'))
    (neg_pos.mpr (log_neg (by linarith) (by linarith))))

/-- **Finite stability.** Charge rank at the tangent intercept,
gates at its slope and deviations by the Pinsker remainder. -/
theorem IsBasis.rigidity_bound (hM : S.IsBasis M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (hg : ∑ j, (M j).weight ≤ g)
    (hn : 2 * n ≤ 3 * S.numLogical + 1) (hp : 0 < p) (hp' : p < 1 / 2) :
    let K := 3 * (S.numLogical : ℝ) + 1
    log K + rigidity p * layoutLoss p r g S M ≤
      r * binEntropy p + (2 * (g : ℝ) / K - r * p) * negLogit p := by
  have h₀ := rigidity_pos hp hp'
  have hb := negLogit_pos hp hp'
  have hc : rigidity p ≤ 2 := min_le_left _ _
  have hc' : rigidity p ≤ negLogit p / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he : rigidity p ≤ binEntropy p - p * negLogit p := by
    have hh : rigidity p ≤ -log (1 - p) := (min_le_right _ _).trans (min_le_right _ _)
    refine hh.trans ?_
    simp only [binEntropy, negLogit, log_inv]
    exact le_of_eq (by ring)
  let K := 3 * (S.numLogical : ℝ) + 1
  have hk : 0 < K := by unfold K; positivity
  have hh := hM.isGeneratedBy.layer_stability hd hp hp' h₀.le hc (fun j => by
    have hw : (M j).weight ≤ n := by simpa using (M j).weight_le_card
    have hw' : 2 * ((M j).weight : ℝ) ≤ K := by
      unfold K
      exact_mod_cast (show 2 * (M j).weight ≤ 3 * S.numLogical + 1 by omega)
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one hk).mpr hw')).trans
      (by linarith))
  rw [Fintype.card_fin] at hh
  have hw : (∑ j, (M j).weight : ℕ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hx := mul_le_mul_of_nonneg_right (show rigidity p ≤ negLogit p by linarith)
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hw)) hk.le)
  have hy := mul_le_mul_of_nonneg_left he
    (sub_nonneg.mpr (show (S.rank : ℝ) ≤ r by exact_mod_cast hr))
  simp only [layoutLoss, Nat.cast_sub hr, Nat.cast_sub hg, mul_sub, sub_div] at *
  unfold K at hx
  linarith

private theorem loss_unit (hM : S.IsBasis M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (hg : ∑ j, (M j).weight ≤ g)
    (hn : 3 * r ≤ n) (hr' : 0 < r) (hp : 0 < p) (hp' : p < 1 / 2) :
    layoutLoss p r g S M / r ≤
      (binEntropy p + (2 * ((g : ℝ) / (n * (r : ℝ))) / (3 * (1 - (r : ℝ) / n)) - p) *
        negLogit p - log n / r) / rigidity p := by
  have hs := S.rank_add_numLogical
  rw [Fintype.card_fin] at hs
  have hh := hM.rigidity_bound hd hr hg (by omega) hp hp'
  let K := 3 * (S.numLogical : ℝ) + 1
  have ha : 0 < (r : ℝ) := by positivity
  have hn' : (r : ℝ) < n := by exact_mod_cast (show r < n by omega)
  have hx := ha.trans hn'
  have hw : 3 * ((n : ℝ) - r) ≤ K := by
    rw [mul_sub, sub_le_iff_le_add]
    unfold K
    exact_mod_cast (show 3 * n ≤ 3 * S.numLogical + 1 + 3 * r by omega)
  have hl : log n ≤ log K := log_le_log hx
    (by unfold K; exact_mod_cast (show n ≤ 3 * S.numLogical + 1 by omega))
  have h₁ : 2 * ((g : ℝ) / (n * (r : ℝ))) / (3 * (1 - (r : ℝ) / n)) * r =
      2 * (g : ℝ) / (3 * ((n : ℝ) - r)) := by
    have h' := sub_pos.mpr hn'
    have h'' := sub_pos.mpr ((div_lt_one hx).mpr hn')
    field_simp
  have h₂ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 * g by positivity)
      (mul_pos (by norm_num : (0 : ℝ) < 3) (sub_pos.mpr hn')) hw) (negLogit_pos hp hp').le
  rw [← h₁] at h₂
  rw [le_div_iff₀ (rigidity_pos hp hp'), div_mul_eq_mul_div, div_le_iff₀ ha, sub_mul,
    div_mul_cancel₀ _ ha.ne']
  unfold K at hl h₂
  linarith

/-- **Every nearly optimal basis concentrates.** At a fixed
logarithmic multiplier strictly above one, any family whose gate
budget has the sharp leading term spends almost all of it on
a basis, uses almost all the allowed checks and has vanishing
mean squared deviation in normalized row weights. -/
theorem layoutLoss_limit {α : Type*} {l : Filter α} {N R G : α → ℕ}
    {C : ∀ i, StabCode (Fin (N i))} {B : ∀ i, Fin (C i).rank → Pauli (Fin (N i))}
    (hn : Tendsto N l atTop) (hp : 0 < p) (hp' : p < 1 / 2)
    (hr : Tendsto (fun i => log (N i) / R i) l (𝓝 (binEntropy p)))
    (hg : Tendsto (fun i => (G i : ℝ) / (N i * (R i : ℝ))) l (𝓝 (3 * p / 2)))
    (hc : ∀ᶠ i in l, (C i).IsBasis (B i) ∧ (C i).DistGE 3 ∧
      (C i).rank ≤ R i ∧ ∑ j, (B i j).weight ≤ G i) :
    Tendsto (fun i => layoutLoss p (R i) (G i) (C i) (B i) / R i) l (𝓝 0) := by
  have hs := LayerScale.small_of_log hn (binEntropy_pos hp (by linarith)) hr
  have h₀ : Tendsto (fun i => (R i : ℝ) / N i) l (𝓝 0) := by simpa using hs.negligible 1
  have h₁ := (hg.const_mul 2).div ((h₀.const_sub 1).const_mul 3) (by norm_num)
  have h₂ := ((((h₁.sub_const p).mul_const (negLogit p)).const_add (binEntropy p)).sub hr).div_const
    (rigidity p)
  rw [show (binEntropy p + (2 * (3 * p / 2) / (3 * (1 - 0)) - p) * negLogit p -
    binEntropy p) / rigidity p = 0 by ring] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (Eventually.of_forall fun _ => div_nonneg (layoutLoss_nonneg _ _ _ _ _) (Nat.cast_nonneg _)) ?_
  filter_upwards [hs.room, hs.rows.eventually (eventually_gt_atTop 0), hc] with i hi hr hc
  have := LayerWindow.enough hi
  exact loss_unit hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (by omega) hr hp hp'

end StabCode
