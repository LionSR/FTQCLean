/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.OptimalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The leading resource constants in the low-noise limit

New scaling law for Fowler's reset memory (arXiv:1206.0800v2,
Fig. 2). Write `r = log₂(1/p)`, `N = k + floor(log₂(T+1))`.
As `p` goes to zero with `r = o(N)`, the optimal distance is
asymptotic to `2 N / r` and the optimal number of positions in
one round to `16 (N / r)²`. Ordinary blossom achieves both constants.
The Hadamard-step rate may vary arbitrarily between zero and `p`.
-/

open Filter Topology Real ComposableFT

namespace FowlerCircuit.Sizing

noncomputable section

/-- Information scale of the physical error rate in bits. -/
def rateLog (p : ℝ) : ℝ := log p⁻¹ / log 2

/-- Certified bits of suppression per unit distance. -/
def bits (p : ℝ) : ℕ := ⌊(rateLog p - 8) / 2⌋₊

/-- An explicit distance using no edge subdivisions. -/
def unitDistance (p : ℝ) (T k : ℕ) : ℕ := distanceCap T k (bits p)

variable {p h : ℝ} {T k d : ℕ}

private theorem bit_bounds (hr : 12 ≤ rateLog p) :
    2 ≤ bits p ∧ 2 * (bits p : ℝ) + 8 ≤ rateLog p ∧ rateLog p ≤ 2 * (bits p : ℝ) + 10 := by
  unfold bits
  have hf := Nat.floor_le (by linarith : 0 ≤ (rateLog p - 8) / 2)
  have hl := Nat.lt_floor_add_one ((rateLog p - 8) / 2)
  refine ⟨Nat.le_floor ?_,by linarith,by linarith⟩
  push_cast
  linarith

theorem rate_band (hp : 0 < p) (hr : 12 ≤ rateLog p) :
    1 / 2 ^ (2 * bits p + 10) ≤ p ∧ p ≤ 1 / 2 ^ (2 * bits p + 8) := by
  obtain ⟨_,hl,hu⟩ := bit_bounds hr
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [rateLog,le_div_iff₀ h2] at hl
  rw [rateLog,div_le_iff₀ h2] at hu
  rw [one_div,one_div]
  constructor
  · have h : p⁻¹ ≤ 2 ^ (2 * bits p + 10) := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
      push_cast
      exact hu
    simpa using (inv_le_inv₀ (by positivity) (by positivity)).mpr h
  · have h : 2 ^ (2 * bits p + 8) ≤ p⁻¹ := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
      push_cast
      exact hl
    simpa using (inv_le_inv₀ (by positivity) (by positivity)).mpr h

theorem unitDistance_works (b : CheckBasis) (hp : 0 < p) (hr : 12 ≤ rateLog p)
    (hh : 0 ≤ h) (hhp : h ≤ p) (T k : ℕ) :
    tvDist (memoryLaw p h (blossomDecoder b (unitDistance p T k - 1) T))
      (delta (some 0)) ≤ 1 / 2 ^ k :=
  distanceCap_works b (bit_bounds hr).1 hp.le hh hhp (rate_band hp hr).2 T k

private theorem width_bounds (b : CheckBasis) (hp : 0 < p) (hr : 12 ≤ rateLog p)
    (hh : 0 ≤ h) (hhp : h ≤ p) (hk : 2 ≤ k)
    (hmin : optimalDistance b p h T k ≤ d) (hmax : d ≤ unitDistance p T k) :
    let N := demand T k
    let r := rateLog p
    1 ≤ d ∧
    2 * N - 4 - r ≤ (r + 2) * d ∧
    (r - 10) * d ≤ 2 * N + 2 * (Nat.clog 2 (N + 1) : ℝ) + 8 + 2 * r := by
  obtain ⟨ha,hl,hu⟩ := bit_bounds hr
  obtain ⟨hlo,hhi⟩ := rate_band hp hr
  obtain ⟨hw,hd,_⟩ := optimalDistance_bounds b ha hk hlo hhi hh hhp T
  have hd' : (demand T k : ℝ) ≤ ((bits p : ℝ) + 5) * (d + 1) + 1 := by
    exact_mod_cast hd.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmin 1)) 1)
  have he : (bits p : ℝ) * d ≤ (demand T k : ℝ) + Nat.clog 2 (demand T k + 1) + 4 +
      2 * bits p := by
    exact_mod_cast (Nat.mul_le_mul_left (bits p) hmax).trans (distanceCap_le ha T k)
  dsimp only
  refine ⟨hw.1.trans hmin,?_,?_⟩
  · linarith only [hd',hl,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) d)]
  · linarith only [he,hl,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) d)]

private theorem clog_negligible :
    Tendsto (fun n : ℕ => (Nat.clog 2 (n + 1) : ℝ) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hu : Tendsto (fun n : ℕ => log n / n / log 2 + 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hl.div_const (log 2)).add (hn.const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n)
  have he : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have ht : (Nat.log 2 n : ℝ) ≤ log n / log 2 := by
    rw [le_div_iff₀ (log_pos (by norm_num)),← log_pow]
    exact log_le_log (by positivity) he
  rw [div_right_comm (log n),← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_trans (by exact_mod_cast hc : (Nat.clog 2 (n + 1) : ℝ) ≤ (Nat.log 2 n : ℝ) + 1)
    (by linarith)

private theorem ratio_bounds {N r D j : ℝ} (hr : 12 ≤ r) (hN : 0 < N)
    (hl : 2 * N - 4 - r ≤ (r + 2) * D) (hu : (r - 10) * D ≤ 2 * N + 2 * j + 8 + 2 * r) :
    (2 - 4 / N - r / N) / (1 + 2 / r) ≤ r * D / N ∧
    r * D / N ≤ (2 + 2 * (j / N) + 8 / N + 2 * (r / N)) / (1 - 10 / r) := by
  have hr' : 0 < r := by linarith
  have hx : 0 < 1 - 10 / r := sub_pos.mpr ((div_lt_one hr').mpr (by linarith))
  rw [div_le_iff₀ (by positivity),le_div_iff₀ hx]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

variable {ι : Type*} {l : Filter ι} {P H : ι → ℝ} {R K D : ι → ℕ}

/-- Two sharp leading constants for a family of patch distances.
The normalization uses `r/N`, with no rounding of the noise rate. -/
def SharpCost (l : Filter ι) (P : ι → ℝ) (R K D : ι → ℕ) : Prop :=
  Tendsto (fun i => rateLog (P i) * D i / demand (R i) (K i)) l (𝓝 2) ∧
    Tendsto (fun i => (rateLog (P i) / demand (R i) (K i)) ^ 2 * positions (D i)) l (𝓝 16)

private theorem tendsto_width (b : CheckBasis)
    (hp : Tendsto P l (𝓝[>] 0))
    (hw : ∀ᶠ i in l, 2 ≤ K i ∧ 0 ≤ H i ∧ H i ≤ P i)
    (hs : Tendsto (fun i => rateLog (P i) / demand (R i) (K i)) l (𝓝 0))
    (hd : ∀ᶠ i in l, 12 ≤ rateLog (P i) → 0 < P i → 2 ≤ K i → 0 ≤ H i → H i ≤ P i →
      optimalDistance b (P i) (H i) (R i) (K i) ≤ D i ∧
        D i ≤ unitDistance (P i) (R i) (K i)) :
    SharpCost l P R K D := by
  let N := fun i => demand (R i) (K i)
  let r := fun i => rateLog (P i)
  have hr : Tendsto r l atTop :=
    (tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hp)).atTop_div_const
      (log_pos (by norm_num))
  have hn : ∀ᶠ i in l, 0 < (N i : ℝ) := by
    filter_upwards [hw] with i hi
    have h := hi.1
    exact_mod_cast (by unfold N demand; omega : 0 < N i)
  have hN : Tendsto (fun i => (N i : ℝ)) l atTop := by
    refine tendsto_atTop_mono' l ?_ hr
    filter_upwards [hn,hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with i h1 h2
    exact le_of_lt ((div_lt_one h1).mp h2)
  have hc : Tendsto (fun i => (Nat.clog 2 (N i + 1) : ℝ) / N i) l (𝓝 0) :=
    clog_negligible.comp (tendsto_natCast_atTop_iff.mp hN)
  have hl : Tendsto (fun i => (2 - 4 / N i - r i / N i) / (1 + 2 / r i)) l (𝓝 2) := by
    have h2 : Tendsto (fun _ : ι => (2 : ℝ)) l (𝓝 2) := tendsto_const_nhds
    simpa [Pi.div_def] using ((h2.sub (hN.const_div_atTop 4)).sub hs).div
      ((hr.const_div_atTop 2).const_add 1) (by norm_num)
  have hu : Tendsto (fun i => (2 + 2 * ((Nat.clog 2 (N i + 1) : ℝ) / N i) +
      8 / N i + 2 * (r i / N i)) / (1 - 10 / r i)) l (𝓝 2) := by
    simpa [Pi.div_def] using ((((hc.const_mul 2).const_add 2).add (hN.const_div_atTop 8)).add
      (hs.const_mul 2)).div ((hr.const_div_atTop 10).const_sub 1) (by norm_num)
  have hb : ∀ᶠ i in l, 1 ≤ D i ∧
      (2 - 4 / N i - r i / N i) / (1 + 2 / r i) ≤ r i * D i / N i ∧
      r i * D i / N i ≤ (2 + 2 * ((Nat.clog 2 (N i + 1) : ℝ) / N i) +
        8 / N i + 2 * (r i / N i)) / (1 - 10 / r i) := by
    filter_upwards [hn,hr.eventually (eventually_ge_atTop 12),hp.eventually self_mem_nhdsWithin,
      hw,hd] with i hn' hr' hp' hw' hd'
    obtain ⟨hk,hh,hhp⟩ := hw'
    obtain ⟨hmin,hmax⟩ := hd' hr' hp' hk hh hhp
    obtain ⟨h₁,h₂,h₃⟩ := width_bounds b hp' hr' hh hhp hk hmin hmax
    exact ⟨h₁,ratio_bounds hr' hn' h₂ h₃⟩
  have ht : Tendsto (fun i => r i * D i / N i) l (𝓝 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ hi => hi.2.1)
      (hb.mono fun _ hi => hi.2.2)
  refine ⟨ht,?_⟩
  have hlim : Tendsto (fun i => (2 * (r i * D i / N i) - r i / N i) ^ 2) l (𝓝 16) := by
    convert ((ht.const_mul 2).sub hs).pow 2 using 2
    norm_num
  refine hlim.congr' ?_
  filter_upwards [hb] with i hi
  unfold positions
  push_cast [Nat.cast_sub hi.1]
  change _ = (r i / (N i : ℝ)) ^ 2 * _
  ring

/-- **Sharp distance and patch area.** For every family of positive
rates tending to zero with `log₂(1/p) = o(k + floor(log₂(T+1)))`,
the leading costs are `2` and `16` for both the all-decoder optimum
and an explicit ordinary blossom patch. This includes both schedules. -/
theorem optimal_and_unit_scaling (b : CheckBasis)
    (hp : Tendsto P l (𝓝[>] 0))
    (hw : ∀ᶠ i in l, 2 ≤ K i ∧ 0 ≤ H i ∧ H i ≤ P i)
    (hs : Tendsto (fun i => rateLog (P i) / demand (R i) (K i)) l (𝓝 0)) :
    SharpCost l P R K (fun i => optimalDistance b (P i) (H i) (R i) (K i)) ∧
    SharpCost l P R K (fun i => unitDistance (P i) (R i) (K i)) := by
  have hcomp : ∀ᶠ i in l, 12 ≤ rateLog (P i) → 0 < P i → 2 ≤ K i → 0 ≤ H i → H i ≤ P i →
      optimalDistance b (P i) (H i) (R i) (K i) ≤ unitDistance (P i) (R i) (K i) := by
    refine Eventually.of_forall fun i hr hi hk hh hhp => ?_
    obtain ⟨hlo,hhi⟩ := rate_band hi hr
    exact (optimalDistance_bounds b (bit_bounds hr).1 hk hlo hhi hh hhp _).2.2
  exact ⟨tendsto_width b hp hw hs
    (hcomp.mono fun _ hi hr h₀ hk hh hhp => ⟨le_rfl,hi hr h₀ hk hh hhp⟩),
    tendsto_width b hp hw hs
    (hcomp.mono fun _ hi hr h₀ hk hh hhp => ⟨hi hr h₀ hk hh hhp,le_rfl⟩)⟩

end

end FowlerCircuit.Sizing
