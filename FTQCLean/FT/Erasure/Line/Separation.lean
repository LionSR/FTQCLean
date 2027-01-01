/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.ParallelSeparation
import FTQCLean.FT.Erasure.Line.Advantage

/-!
# A strict local maximum with an extensive sparse-code gain

In the regime of less than half loss, small perturbations in every
direction decrease coherent information. Nevertheless a five-site
section already admits a higher value. On long lines with a positive
gap over the bare rate, a single family of sparse codes approaches the
full stabilizer gain and also has growing distance and vanishing failure.
-/

open Finset Filter PatternLoss Real
open scoped Topology

namespace HazardLoss.Line

variable {p δ ε : ℝ} {n w : ℕ}

private theorem strictLocal_of_odds {β : Type} [Fintype β] [DecidableEq β] (H : β → Finset (Fin n))
    (h : SupportOdds (lost H) (faultWeight fun _ => p) ((1 - p) ^ w))
    (hp : 0 ≤ p) (hp' : p < 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hgap : δ < 4 * (1 - p) ^ w - 2) :
    StrictLocal (lost H) (faultWeight fun _ => p) δ := by
  refine h.strictLocal (faultWeight_nonneg (fun _ => hp) (fun _ => hp'.le))
    (sum_faultWeight _) ⟨∅, ?_, lost_empty _⟩
    (pow_le_one₀ (sub_nonneg.mpr hp'.le) (sub_le_self _ hp)) hδ hδ' hgap
  rw [faultWeight_eq_pow, card_empty, pow_zero, one_mul]
  have : 0 < 1 - p := sub_pos.mpr hp'
  positivity

/-- On a stationary section the baseline term has no boundary correction. -/
theorem inputInfo_clipped (n w : ℕ) (p : ℝ) (ρ : Matrix (Fin n → F2) (Fin n → F2) ℂ) :
    inputInfo (lost (clipped n w)) (faultWeight fun _ => p) ρ =
      coherentGain (lost (clipped n w)) (faultWeight fun _ => p) ρ +
        n * (2 * (1 - p) ^ w - 1) * log 2 := by
  rw [inputInfo_eq _ (sum_faultWeight _), expected_clipped, Fintype.card_fin]
  ring

private theorem FiveSite.values (p : ℝ) :
    let X := lost (clipped 5 2)
    let u := faultWeight (fun _ : Fin (5 + (2 - 1)) => p)
    inputInfo X u (((2 : ℂ) ^ 5)⁻¹ • 1) = 5 * (2 * (1 - p) ^ 2 - 1) * log 2 ∧
    inputInfo X u FiveSite.code.mixedState =
      (2 - 5 * (1 - p) ^ 2 + 5 * (1 - p) ^ 4 - 4 * (1 - p) ^ 5) * log 2 +
      5 * (2 * (1 - p) ^ 2 - 1) * log 2 := by
  intro X u
  have hu := coherentGain_uniform X u
  rw [Fintype.card_fin] at hu
  have he := (coherentGain_mixedState X u FiveSite.code).trans
    (congrArg (· * log 2) (FiveSite.rank_gain p))
  have ha := inputInfo_clipped 5 2 p
  rw [Nat.cast_ofNat] at ha
  exact ⟨(ha _).trans ((congrArg (· + _) hu).trans (zero_add _)),
    (ha _).trans (congrArg (· + _) he)⟩

theorem strictLocal_clipped (n : ℕ) (hp : 0 ≤ p) (hp' : p < 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * (1 - p) ^ w - 2) :
    StrictLocal (lost (clipped n w)) (faultWeight fun _ => p) δ :=
  strictLocal_of_odds _ (clipped_odds n hp hp'.le (by linarith only [hδ, hgap]))
    hp hp' hδ hδ' hgap

set_option maxRecDepth 8192 in
/-- **Finite separation at positive bare coherent information.** Six independent
triggers, with clipping at both ends, act on five qubits. Every nontrivial input
in the stated spectral band loses information, but the two-check code gains
exactly 570/84035 bits over the maximally mixed input. -/
theorem FiveSite.separation (hδ : 0 ≤ δ) (hδ' : δ < 2 / 49) :
    let X := lost (clipped 5 2)
    let u := faultWeight (fun _ : Fin (5 + (2 - 1)) => (2 / 7 : ℝ))
    StrictLocal X u δ ∧
    inputInfo X u (((2 : ℂ) ^ 5)⁻¹ • 1) = 5 / 49 * log 2 ∧
    inputInfo X u FiveSite.code.mixedState = (5 / 49 + 570 / 84035) * log 2 := by
  have hr : δ < 4 * (1 - 2 / 7) ^ 2 - 2 := by linarith only [hδ']
  have hδ1 : δ ≤ 1 := by linarith only [hδ']
  have h₁ : 5 * (2 * (1 - 2 / 7) ^ 2 - 1) * log 2 = 5 / 49 * log 2 := by ring
  have h₂ : (2 - 5 * (1 - 2 / 7) ^ 2 + 5 * (1 - 2 / 7) ^ 4 - 4 * (1 - 2 / 7) ^ 5) *
      log 2 + 5 * (2 * (1 - 2 / 7) ^ 2 - 1) * log 2 = (5 / 49 + 570 / 84035) * log 2 := by ring
  refine ⟨?_, (values (2 / 7)).1.trans h₁, (values (2 / 7)).2.trans h₂⟩
  exact strictLocal_clipped (p := 2 / 7) (δ := δ) (w := 2) 5
    (by norm_num) (by norm_num) hδ hδ1 hr

set_option maxRecDepth 8192 in
/-- **One fixed channel, all tensor powers.** The same spectral band
works for entangled inputs across any number m of uses. Maximal mixing
gives 5m/49 bits. The true channel optimum is at least 570m/84035 bits
larger. See `PatternLoss.StrictLocal.outCohInfo_pi_lt` for the strict
comparison in the original grouped input coordinates. -/
theorem FiveSite.tensor_separation (m : ℕ) (hδ : 0 ≤ δ) (hδ' : δ < 2 / 49) :
    let X := lost (clipped 5 2)
    let u := faultWeight (fun _ : Fin (5 + (2 - 1)) => (2 / 7 : ℝ))
    let Y := parallel (Fin m) X
    let v := DiscreteEntropy.iid (M := Fin m) u
    StrictLocal Y v δ ∧
    inputInfo Y v (((2 : ℂ) ^ Fintype.card (Fin 5 × Fin m))⁻¹ • 1) =
      m * (5 / 49 * log 2) ∧
    m * ((5 / 49 + 570 / 84035) * log 2) ≤
      Capacity.chanCohInfo ((channel (α := F2) X u).tensorPow m) := by
  intro X u Y v
  have hp : ∀ a, 0 ≤ u a := faultWeight_nonneg (fun _ => by norm_num) (fun _ => by norm_num)
  have hu : ∑ a, u a = 1 := sum_faultWeight _
  obtain ⟨_, h₁, h₂⟩ := FiveSite.separation hδ hδ'
  have ht := inputInfo_uniform_parallel (Fin m) X hu
  rw [Fintype.card_fin m, Fintype.card_fin 5] at ht
  have hh := inputInfo_le_tensorPow X hp hu FiveSite.code m
  refine ⟨?_, ht.trans (congrArg ((m : ℝ) * ·) h₁), ?_⟩
  · have ho : SupportOdds X u (25 / 49) := by
      rw [show (25 / 49 : ℝ) = (1 - 2 / 7) ^ 2 by norm_num]
      exact clipped_odds (p := 2 / 7) (w := 2) 5 (by norm_num) (by norm_num) (by norm_num)
    refine ho.strictLocal_parallel _ hp hu ⟨∅, ?_, lost_empty _⟩ (by norm_num) hδ
      (by linarith only [hδ']) (by linarith only [hδ'])
    unfold u
    rw [faultWeight_eq_pow]
    norm_num
  exact le_trans (congrArg ((m : ℝ) * ·) h₂.symm).le hh

/-- Strict local maximality on any finite open array. -/
theorem strictLocal_window (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * (1 - p) ^ w - 2) :
    StrictLocal (lost (window n w)) (faultWeight fun _ => p) δ := by
  have hq : 1 / 2 ≤ (1 - p) ^ w := by linarith
  have hp₁ : p < 1 := hp'.lt_of_ne fun he => by
    rw [he, sub_self, zero_pow hw.ne'] at hq
    norm_num at hq
  exact strictLocal_of_odds _ (window_odds n hw hp hp' hq) hp hp₁ hδ hδ' hgap

/-- Achieve a given encoded rate and a given excess over transmitting
uncoded qubits, with the same code. The decoder only needs the loss flags. -/
def SparseGain (n w : ℕ) (p : ℝ) (W : ℕ) (c R g : ℝ) : Prop :=
  ∃ S : StabCode (Fin n), S.HasBoundedChecks W W ∧ R * n ≤ S.numLogical ∧
    (∃ D : ℕ, c * √((n : ℝ) / w) ≤ D ∧ S.DistGE D) ∧
    erasureFailure (buffered n w) S (faultWeight fun _ => p) ≤ exp (-(c * √((n : ℝ) / w))) ∧
    g * n * log 2 ≤ coherentGain (lost (window n w)) (faultWeight fun _ => p) S.mixedState

/-- One choice of parameters for all widths and trigger probabilities.
An additive tolerance ε controls both rate and gain per qubit. -/
theorem uniform_sparse_gain (hε : 0 < ε) :
    ∃ W K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (p : ℝ), 0 < w → 0 ≤ p → p ≤ 1 →
      K * w ≤ n → ε / 4 ≤ stabilizerRate w p →
      SparseGain n w p W c (stabilizerRate w p - ε / 4)
        (stabilizerRate w p - (2 * (1 - p) ^ w - 1) - ε) := by
  obtain ⟨W, K, c, hc, h⟩ := uniform_supply (show 0 < ε / 2 by positivity)
  refine ⟨W, K, c, hc, fun n w p hw hp hp' hfit hr => ?_⟩
  obtain ⟨hn, hb, he, hs⟩ := h n w p hw hp hp' hfit
  rw [show ε / 2 / 2 = ε / 4 by ring] at hs
  obtain ⟨S, hW, hk, hd, hf, hnet⟩ := (hs hr).exists_net hp hp'
  refine ⟨S, hW, hk, hd, hf, ?_⟩
  have hθ := density_of_stabilizerRate_pos hw hp hp' (by linarith)
  have hbd := (boundary n w hp hp').1
  rw [← expected_card] at hbd
  have he' := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n)
  have hb' := (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp
    (show 2 * (w : ℝ) / n ≤ ε / 2 by rw [mul_div_assoc]; exact hb)
  have hcost := mul_le_mul_of_nonneg_left
    (show ((w : ℝ) - 1) * p ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) w)
  have hi := inputInfo_mixedState (lost (window n w)) (sum_faultWeight (fun _ => p)) S
  rw [inputInfo_eq _ (sum_faultWeight _), Fintype.card_fin] at hi
  rw [eq_sub_of_add_eq hi, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
  linarith only [hnet, hbd, he', hb', hcost]

section Asymptotic

variable {d : ℕ → ℕ} {u : ℕ → ℝ} {θ q s R : ℝ}

/-- The bulk survival probability in the wide-pulse limit. -/
theorem survival_density_limit (hw : Tendsto d atTop atTop)
    (hp : ∀ n, 0 ≤ u n) (hp' : ∀ n, u n ≤ 1)
    (h : Tendsto (fun n => d n * u n) atTop (𝓝 θ)) :
    Tendsto (fun n => (1 - u n) ^ d n) atTop (𝓝 (exp (-θ))) := by
  have hθ := ge_of_tendsto h (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg _) (hp n))
  have hlim := h.sub ((poisson_density hθ).comp hw)
  rw [sub_self] at hlim
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0),
    Metric.tendsto_nhds.mp hlim ε hε] with n hn hdist
  obtain ⟨ha, hb, _⟩ := poisson_bounds hθ (d n)
  have he := abs_pow_sub_pow_le (1 - u n) (1 - poisson θ (d n)) (d n)
  rw [abs_of_nonneg (sub_nonneg.mpr (hp' n)), abs_of_nonneg (sub_nonneg.mpr hb),
    sub_sub_sub_cancel_left, abs_sub_comm (poisson θ (d n))] at he
  have hx := pow_le_one₀ (n := d n - 1)
    (le_max_of_le_left (sub_nonneg.mpr (hp' n)))
    (max_le (sub_le_self _ (hp n)) (sub_le_self _ ha))
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, ← mul_sub, abs_mul,
    Nat.abs_cast] at hdist
  rw [Real.dist_eq, ← poisson_survival hn θ]
  apply he.trans_lt
  refine (mul_le_of_le_one_right (by positivity) hx).trans_lt ?_
  rwa [mul_comm]

/-- Local/global separation for any sublinear widths with limiting
survival q and limiting stabilizer rate s. The spectral radius is
independent of array length. The gain is extensive in array length. -/
theorem separation_of_limits (hw : ∀ᶠ n in atTop, 0 < d n)
    (hp : ∀ n, 0 ≤ u n) (hp' : ∀ n, u n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 0))
    (hq : Tendsto (fun n => (1 - u n) ^ d n) atTop (𝓝 q))
    (hs : Tendsto (fun n => stabilizerRate (d n) (u n)) atTop (𝓝 s))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * q - 2)
    (hR : 2 * q - 1 < R) (hR' : R < s) :
    ∃ W : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      StrictLocal (lost (window n (d n))) (faultWeight fun _ => u n) δ ∧
      SparseGain n (d n) (u n) W c R (R - (2 * q - 1)) := by
  let ε := (s - R) / 4
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨W, K, c, hc, H⟩ := uniform_sparse_gain hε
  refine ⟨W, c, hc, ?_⟩
  filter_upwards [hw, eventually_fits K hw hsize, hq.eventually_const_lt
    (show (δ + 2) / 4 < q by linarith), hq.eventually_lt_const
      (show q < q + ε / 2 by linarith), hs.eventually_const_lt
        (show R + 2 * ε < s by unfold ε; linarith)] with n hn hfit h₁ h₂ h₃
  have hr : ε / 4 ≤ stabilizerRate (d n) (u n) := by linarith
  obtain ⟨S, hb, hk, hd, hf, hg⟩ := H n _ _ hn (hp n) (hp' n) hfit hr
  refine ⟨strictLocal_window hn (hp n) (hp' n) hδ hδ' (by linarith),
    S, hb, le_trans ?_ hk, hd, hf, le_trans ?_ hg⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (log_nonneg (by norm_num))

/-- Every density between the onset of the stabilizer gain and half loss
has a strictly locally maximizing uncoded input, beaten at any prescribed
rate below the stabilizer optimum and above the bare rate. -/
theorem density_separation (hw : Tendsto d atTop atTop)
    (hp : ∀ n, 0 ≤ u n) (hp' : ∀ n, u n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 0))
    (h : Tendsto (fun n => d n * u n) atTop (𝓝 θ))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * exp (-θ) - 2)
    (hR : 2 * exp (-θ) - 1 < R) (hR' : R < continuumRate θ) :
    ∃ W : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      StrictLocal (lost (window n (d n))) (faultWeight fun _ => u n) δ ∧
      SparseGain n (d n) (u n) W c R (R - (2 * exp (-θ) - 1)) :=
  separation_of_limits (hw.eventually (eventually_gt_atTop 0)) hp hp' hsize
    (survival_density_limit hw hp hp' h) (rate_density_limit hw hp hp' h)
    hδ hδ' hgap hR hR'

end Asymptotic
end HazardLoss.Line
