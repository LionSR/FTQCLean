/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Sphere
import FTQCLean.FT.Memory.BlockSize.Redundancy
import FTQCLean.FT.Noise.TailBounds.CountEntropy

/-!
# How large a block is forced by an efficient check fraction?

Write `k` for payload, `r` for rank, `L = log(1/p)` and `x = kp`.
In the active regime `ε < mp` the layer test holds at every
integer radius. It forces `x / L → ∞` when `r log 2 ∼ x L`. In
particular integer rounding at radius `⌊x⌋` then costs `o(x)` nats.
This will allow additive and measurement-cost converses.
-/

open Filter Real Topology IsLocalStochastic.Count QHBCrude

namespace StabCode.Memory

variable {k r t : ℕ} {p ε u : ℝ}

/-- A numerical condition supplied by the exact single-stage reduction.
It has no dependence on the decoder, check list or schedule. -/
structure LayerTest (k r : ℕ) (p : ℝ) : Prop where
  payload : 0 < k
  rank : 0 < r
  positive : 0 < p
  probability : p ≤ 1
  bound : ∀ t ≤ k, 2 * p ≤ sharp k t p → w t k ≤ 2 ^ (r + 1)

theorem Reliable.layerTest {ι κ J B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq B]
    {S : StabCode ι} {M : κ → Pauli ι} {block : J → B}
    (hr : Reliable S M block p ε) (hM : S.IsGeneratedBy M) (hk : 0 < S.numLogical)
    (hp : 0 < p) (hp' : p ≤ 1) (he : ε < 1) (ha : ε < Fintype.card J * p) :
    LayerTest S.numLogical S.rank p := by
  have hd := hr.distance_sharp hM hp.le hp' he (t := 1) (by rwa [pow_one])
  have h₀ := (redundancy_of_distance hk hd).1
  refine ⟨hk, by omega, hp, hp', fun t ht h => ?_⟩
  have h₁ : ε / Fintype.card J < p := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hh := (hr.readsLayer hM hp.le hp' he ht (by linarith : 0 < sharp _ _ _)
    (δ := 1 / 2) (by linarith)).packing
  rw [pow_succ]
  exact_mod_cast (by linarith only [hh] : (w t S.numLogical : ℝ) ≤ 2 ^ S.rank * 2)

/-- Elementary lower bound on a binomial coefficient. -/
theorem choose_ratio (ht : 0 < t) (hk : t ≤ k) :
    ((k : ℝ) / t) ^ t ≤ k.choose t := by
  have hp : 0 < k := ht.trans_le hk
  have h : (t : ℝ) / k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have hh := pow_le_of_mean hk (by positivity) h zero_le_one le_rfl
    (by rw [mul_div_cancel₀ _ (by positivity), mul_one])
  rw [one_pow] at hh
  have hd := hh.trans (sharp_le_choose hk (by positivity) h)
  rw [← inv_div, inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact hd

theorem LayerTest.log_bound (h : LayerTest k r p) (ht : 0 < t) (hk : t ≤ k)
    (hx : k * p ≤ t) (hs : log 2 + t * log (t / (k * p)) ≤ log p⁻¹) :
    t * log ((k : ℝ) / t) ≤ r * log 2 := by
  have hp := h.positive
  have hk₀ := h.payload
  have ht' : (0 : ℝ) < t := by positivity
  have hu : 2 * p ≤ (k * p / t) ^ t := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow,
      log_mul (by norm_num) hp.ne', ← inv_div, log_inv]
    rw [log_inv] at hs
    linarith
  have hn := h.bound t hk (hu.trans (pow_le_of_mean hk hp.le h.probability
    (by positivity) ((div_le_one ht').mpr hx) (by rw [mul_div_cancel₀ _ ht'.ne'])))
  rw [w, pow_succ] at hn
  have hd : k.choose t ≤ 2 ^ r := by
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 3) ht
    nlinarith
  have hlog := log_le_log (by positivity : 0 < ((k : ℝ) / t) ^ t)
    ((choose_ratio ht hk).trans (by exact_mod_cast hd : (k.choose t : ℝ) ≤ 2 ^ r))
  rwa [log_pow, log_pow] at hlog

/-- A small relative excess `u / 2` over the leading cost forces
many expected errors even *within a single block*. -/
theorem LayerTest.pressure (h : LayerTest k r p) (hu : 0 < u) (hu' : u ≤ 1)
    (hp : p ≤ 1 / 2) (hL : 16 ≤ log p⁻¹) (hsmall : log (6 * log p⁻¹) ≤ u * log p⁻¹ / 4)
    (hr : r * log 2 < (1 + u / 2) * (k * p) * log p⁻¹) :
    log p⁻¹ < 4 * u * (k * p) := by
  let x := k * p
  let L := log p⁻¹
  have hk := h.payload
  have hp₀ := h.positive
  have hx : 0 < x := by unfold x; positivity
  have hl : 0 < L := by unfold L; linarith
  have h2 : 1 / 2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [log_inv] at hh
    linarith
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast h.rank
  change r * log 2 < (1 + u / 2) * x * L at hr
  change 16 ≤ L at hL
  have hxl : 1 ≤ 4 * x * L := by
    nlinarith only [hr, mul_le_mul_of_nonneg_right hu' (mul_pos hx hl).le,
      mul_le_mul h2 hr' (by norm_num) (by linarith)]
  let t := ⌈(1 + u) * x⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have htk : t ≤ k := by
    apply Nat.ceil_le.mpr
    unfold x
    rw [mul_left_comm]
    apply mul_le_of_le_one_right (by positivity)
    nlinarith
  have ht₁ : (1 + u) * x ≤ t := Nat.le_ceil _
  have ht₂ : (t : ℝ) < (1 + u) * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hxt : x ≤ t := by nlinarith only [ht₁, mul_pos hu hx]
  let y := log (t / x)
  have hy : 0 ≤ y := log_nonneg ((one_le_div hx).mpr hxt)
  have hy₁ : x * y ≤ u * x + 1 := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by positivity : 0 < (t : ℝ) / x)) hx.le
    rw [mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
    unfold y
    linarith
  have hy₂ : y ≤ u * L / 4 := by
    refine (log_le_log (by positivity : 0 < (t : ℝ) / x) ?_).trans hsmall
    rw [div_le_iff₀ hx]
    change (t : ℝ) ≤ 6 * L * x
    nlinarith only [ht₂, hxl, mul_le_mul_of_nonneg_right hu' hx.le,
      mul_le_mul_of_nonneg_right hL hx.le]
  by_contra! hbad
  change 4 * u * x ≤ L at hbad
  have hc : log 2 + t * y ≤ L := by
    have hh : (t : ℝ) * y ≤ (2 * x + 1) * y :=
      mul_le_mul_of_nonneg_right (by nlinarith) hy
    nlinarith only [h2', hh, hy₁, hy₂, hbad, hL, mul_le_mul_of_nonneg_right hu' hl.le]
  have hv := h.log_bound ht htk hxt hc
  have he : log ((k : ℝ) / t) = L - y := by
    unfold y x L
    rw [log_inv, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  rw [he] at hv
  have hly : (1 + u / 2) * L ≤ (1 + u) * (L - y) := by
    nlinarith only [hy₂, mul_le_mul_of_nonneg_right hu' hy]
  have hh := mul_le_mul_of_nonneg_right ht₁ (by nlinarith : 0 ≤ L - y)
  linarith only [mul_le_mul_of_nonneg_right hly hx.le, hh, hr, hv]

variable {α : Type*} {l : Filter α} {K R : α → ℕ} {P : α → ℝ}

/-- The leading packing cost, normalized initially per logical site. -/
structure Efficient (l : Filter α) (K R : α → ℕ) (P : α → ℝ) : Prop where
  test : ∀ᶠ i in l, LayerTest (K i) (R i) (P i)
  noise : Tendsto P l (𝓝 0)
  upper : ∀ a : ℝ, 1 < a → ∀ᶠ i in l, R i * log 2 < a * (K i * P i) * log (P i)⁻¹

namespace Efficient

theorem log_growth (h : Efficient l K R P) : Tendsto (fun i => log (P i)⁻¹) l atTop :=
  tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.noise, h.test.mono fun _ hi => hi.positive⟩))

private theorem small_log (h : Efficient l K R P) (hu : 0 < u) :
    ∀ᶠ i in l, log (6 * log (P i)⁻¹) ≤ u * log (P i)⁻¹ / 4 := by
  have hl := h.log_growth
  have hh := (hl.const_div_atTop (log 6)).add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl)
  rw [add_zero] at hh
  filter_upwards [hh.eventually_lt_const (show 0 < u / 4 by positivity),
    hl.eventually (eventually_gt_atTop 0)] with i hi hp
  simp only [Function.comp_apply, id_eq] at hi
  rw [← add_div, div_lt_iff₀ hp] at hi
  rw [log_mul (by norm_num) hp.ne']
  linarith only [hi]

theorem excess (h : Efficient l K R P) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ i in l, log (P i)⁻¹ < 4 * u * (K i * P i) := by
  filter_upwards [h.test, h.noise.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    h.log_growth.eventually (eventually_ge_atTop 16), h.small_log hu,
    h.upper _ (show 1 < 1 + u / 2 by linarith)] with i ht hp hl hs hr
  exact ht.pressure hu hu' hp.le hl hs hr

/-- **Unavoidable block growth.** Expected marks on the free sites
grow faster than the logarithm of the inverse noise rate. -/
theorem many (h : Efficient l K R P) :
    Tendsto (fun i => K i * P i / log (P i)⁻¹) l atTop := by
  apply tendsto_atTop.2
  intro a
  let b := max a 1
  have hb : 1 ≤ b := le_max_right _ _
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hu : 1 / (4 * b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  filter_upwards [h.excess (by positivity) hu, h.log_growth.eventually
    (eventually_gt_atTop 0)] with i hi hl
  refine (le_max_left a 1).trans ((le_div_iff₀ hl).mpr ?_)
  change b * log (P i)⁻¹ ≤ _
  field_simp at hi
  rw [one_div] at hi
  linarith

theorem mean_growth (h : Efficient l K R P) :
    Tendsto (fun i => K i * P i) l atTop := by
  refine tendsto_atTop_mono' _ ?_ h.log_growth
  filter_upwards [h.many.eventually (eventually_ge_atTop 1),
    h.log_growth.eventually (eventually_gt_atTop 0)] with i hi hl
  exact (one_le_div hl).mp hi

end Efficient

end StabCode.Memory
