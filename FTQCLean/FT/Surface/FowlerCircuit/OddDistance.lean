/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.PowerLaw

/-!
# Discrete patch sizes at low noise

In the reset memory of Fowler (arXiv:1206.0800v2, Fig. 2), round up
the number of faulty links that must be tolerated **before** doubling
and subtracting one. This new two-sided sizing rule is uniform in the
duration, target and rate. If the two integer tests agree they determine
the actual optimal patch, with no search over decoders.
-/

open ComposableFT

namespace FowlerCircuit.Sizing

variable {b : CheckBasis} {p h : ℝ} {a T k d j : ℕ}

/-- A necessary budget for the combined lifetime and accuracy. -/
theorem Attainable.power_budget (hw : Attainable b p h T k d) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hk : 2 ≤ k) :
    (T + 1 : ℝ) * 2 ^ k * p ^ ((d + 1) / 2) ≤ 2 := by
  have h := hw.budget hp hp1 hh hh1 (by omega)
  have hk2 : (4 : ℝ) ≤ 2 ^ k :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hk)
  have hnn : 0 ≤ 2 * ((2 : ℝ) ^ k - 2) := by linarith
  calc
    _ ≤ (T + 1 : ℝ) * (2 * (2 ^ k - 2)) * (4 * p / 3) ^ ((d + 1) / 2) := by
      gcongr ?_ * ?_ * ?_ ^ _ <;> linarith
    _ ≤ 2 := by linarith only [h]

/-- A sufficient budget with the same exponent for all positive distances. -/
theorem unit_of_power_budget (b : CheckBasis) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 16384) (hh : 0 ≤ h) (hhp : h ≤ p) (hd : 1 ≤ d)
    (hb : (T + 1 : ℝ) * 2 ^ k * (2048 * p) ^ ((d + 1) / 2) ≤ 1) :
    tvDist (memoryLaw p h (blossomDecoder b (d - 1) T)) (pointDistOn (some 0)) ≤ 1 / 2 ^ k := by
  refine (unit_tvDist_power hp hp1 hh hhp).trans ?_
  rw [le_div_iff₀ (by positivity),show d - 1 + 2 = d + 1 by omega]
  linarith only [hb]

/-- The demand in bits, rounded up. -/
def demandCeil (T k : ℕ) := Nat.clog 2 ((T + 1) * 2 ^ k)

theorem demandCeil_bounds (T k : ℕ) :
    demand T k ≤ demandCeil T k ∧ demandCeil T k ≤ demand T k + 1 := by
  have h : 2 ^ demand T k ≤ (T + 1) * 2 ^ k := by
    rw [demand,add_comm,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  have he : (T + 1) * 2 ^ k ≤ 2 ^ (demand T k + 1) := by
    rw [demand,add_comm k _,add_right_comm,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide) _).le
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans (Nat.le_pow_clog (by decide) _)), Nat.clog_le_of_le_pow he⟩

/-- The smallest positive distance with failure exponent at least
`⌈N/a⌉` for the unit decoder, when `N` and `a` are positive. -/
def oddDistance (N a : ℕ) := 2 * ((N + a - 1) / a) - 1

theorem oddDistance_le_iff {N : ℕ} (ha : 0 < a) :
    oddDistance N a ≤ d ↔ N ≤ a * ((d + 1) / 2) := by
  have h : (N + a - 1) / a ≤ (d + 1) / 2 ↔ N ≤ a * ((d + 1) / 2) := by
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul ha,Nat.succ_mul,mul_comm _ a]
    omega
  unfold oddDistance
  omega

theorem oddDistance_pos {N : ℕ} (ha : 0 < a) (hN : 0 < N) : 1 ≤ oddDistance N a := by
  by_contra! hx
  have h := (oddDistance_le_iff ha).mp (show oddDistance N a ≤ 0 by omega)
  simp at h
  omega

theorem Attainable.oddDistance_le (hw : Attainable b p h T k d)
    (ha : 0 < a) (hlo : 1 / 2 ^ a ≤ p) (hp1 : p ≤ 1 / 2) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hk : 2 ≤ k) : oddDistance (demandCeil T k - 1) a ≤ d := by
  have hp : 0 ≤ p := le_trans (by positivity) hlo
  have he : (T + 1 : ℝ) * 2 ^ k * (1 / 2 ^ a) ^ ((d + 1) / 2) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _) (by positivity)).trans
      (hw.power_budget hp hp1 hh hh1 hk)
  rw [one_div_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_succ'] at he
  have hc : demandCeil T k ≤ a * ((d + 1) / 2) + 1 :=
    Nat.clog_le_of_le_pow (by exact_mod_cast he)
  rw [oddDistance_le_iff ha]
  omega

/-- Safe odd distance for a given physical rate cap. -/
theorem oddDistance_works (b : CheckBasis) (ha : 3 ≤ a) (hk : 1 ≤ k)
    (hp : 0 ≤ p) (hhi : p ≤ 1 / 2 ^ (a + 11)) (hh : 0 ≤ h) (hhp : h ≤ p) (T : ℕ) :
    let d := oddDistance (demandCeil T k) a
    1 ≤ d ∧ tvDist (memoryLaw p h (blossomDecoder b (d - 1) T)) (pointDistOn (some 0)) ≤ 1 / 2 ^ k
        := by
  have ha' : 0 < a := by omega
  have hN : 0 < demandCeil T k := by
    have h := (demandCeil_bounds T k).1
    unfold demand at h
    omega
  have hd := oddDistance_pos ha' hN
  refine ⟨hd,unit_of_power_budget b hp ?_ hh hhp hd ?_⟩
  · refine hhi.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    exact le_trans (by norm_num : (16384 : ℝ) ≤ 2 ^ 14)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · have hs : 2048 * p ≤ 1 / 2 ^ a := by
      rw [pow_add] at hhi
      rw [le_div_iff₀ (by positivity)] at hhi ⊢
      linarith
    let d := oddDistance (demandCeil T k) a
    have hN' : (T + 1) * 2 ^ k ≤ 2 ^ (a * ((d + 1) / 2)) :=
      (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide)
        ((oddDistance_le_iff ha').mp le_rfl))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _)
      (by positivity)).trans ?_
    rw [one_div_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hN'

/-- **Discrete two-sided design rule.** Only one bit of rounding on the
demand side and twelve bits per required fault separate the bounds. -/
theorem optimalDistance_odd_bounds (b : CheckBasis) (ha : 3 ≤ a) (hk : 2 ≤ k)
    (hlo : 1 / 2 ^ (a + 12) ≤ p) (hhi : p ≤ 1 / 2 ^ (a + 11))
    (hh : 0 ≤ h) (hhp : h ≤ p) (T : ℕ) :
    let d := optimalDistance b p h T k
    let N := demandCeil T k
    Attainable b p h T k d ∧ oddDistance (N - 1) (a + 12) ≤ d ∧ d ≤ oddDistance N a := by
  have hp1 : p ≤ 1 / 2 := by
    refine hhi.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨hd,hu⟩ := oddDistance_works b ha (by omega : 1 ≤ k) (hh.trans hhp) hhi hh hhp T
  have hw : Attainable b p h T k (oddDistance (demandCeil T k) a) := ⟨hd,_,hu⟩
  exact ⟨hw.optimal.1,hw.optimal.1.oddDistance_le (by omega) hlo hp1 hh
    (by linarith) hk,hw.optimal.2⟩

/-- **Exact optimum for a band of lifetimes and target accuracies.**
Distance `2j+1` suffices with ordinary blossom. All smaller distances
are impossible for any decoder, even when `j = 0`. -/
theorem optimalDistance_eq (b : CheckBasis) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 16384)
    (hh : 0 ≤ h) (hhp : h ≤ p) (hk : 2 ≤ k)
    (hlo : 2 < (T + 1 : ℝ) * 2 ^ k * p ^ j)
    (hhi : (T + 1 : ℝ) * 2 ^ k * (2048 * p) ^ (j + 1) ≤ 1) :
    optimalDistance b p h T k = 2 * j + 1 ∧
    tvDist (memoryLaw p h (blossomDecoder b (2 * j) T)) (pointDistOn (some 0)) ≤ 1 / 2 ^ k := by
  have hu := unit_of_power_budget b hp hp1 hh hhp (by omega : 1 ≤ 2 * j + 1)
    (T := T) (k := k) (by rwa [show (2 * j + 1 + 1) / 2 = j + 1 by omega])
  have hw : Attainable b p h T k (2 * j + 1) := ⟨by omega,_,hu⟩
  refine ⟨le_antisymm hw.optimal.2 ?_,hu⟩
  by_contra! he
  have hl := hw.optimal.1.power_budget hp (by linarith) hh (by linarith) hk
  refine (not_le_of_gt hlo) (le_trans ?_ hl)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp (by linarith) (by omega))
    (by positivity)

open Filter Topology in
/-- When the combined lifetime and accuracy lies strictly between
two successive inverse powers of the noise, both the optimal distance
and the exact number of required positions eventually stabilize. -/
theorem eventually_optimalDistance_eq {ι : Type*} {l : Filter ι}
    {P H : ι → ℝ} {R K : ι → ℕ} (b : CheckBasis) (hp : Tendsto P l (𝓝 0))
    (hw : ∀ᶠ i in l, 2 ≤ K i ∧ 0 ≤ H i ∧ H i ≤ P i)
    (hlo : Tendsto (fun i => (R i + 1 : ℝ) * 2 ^ K i * P i ^ j) l atTop)
    (hhi : Tendsto (fun i => (R i + 1 : ℝ) * 2 ^ K i * P i ^ (j + 1)) l (𝓝 0)) :
    ∀ᶠ i in l,
      let d := optimalDistance b (P i) (H i) (R i) (K i)
      d = 2 * j + 1 ∧ positions d = (4 * j + 1) ^ 2 := by
  have hu : Tendsto (fun i => (R i + 1 : ℝ) * 2 ^ K i * (2048 * P i) ^ (j + 1)) l (𝓝 0) := by
    have hm := hhi.mul_const ((2048 : ℝ) ^ (j + 1))
    rw [zero_mul] at hm
    exact hm.congr' (Eventually.of_forall fun i => by dsimp only; rw [mul_pow]; ring)
  filter_upwards [hw,hlo.eventually (eventually_gt_atTop 2),
    hu.eventually (gt_mem_nhds zero_lt_one),
    hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16384))] with i hi hl hh hp
  obtain ⟨hk,hh0,hhp⟩ := hi
  have he := (optimalDistance_eq b (hh0.trans hhp) hp.le hh0 hhp hk hl hh.le).1
  refine ⟨he,?_⟩
  rw [he,positions,Nat.add_sub_cancel]
  ring

end FowlerCircuit.Sizing
