/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Additive
import FTQCLean.Stabilizer.CheckCost.Incidence.HeavyChecks

/-!
# Finite readout constraints at high rate

Write `x=kp`, `L=log(1/p)`. Suppose `x≥L` and the check count
exceeds `xL/log 2` by a relative fraction at most `g≥1/L`.
The weight distribution of *any* generating list then has a
quantitative lower tail bound on the scale `1/p`.
-/

open Real QCode.Sphere QHBCrude

namespace StabCode.Memory

variable {k r t : ℕ} {p g ε b u : ℝ}

private theorem layer_log (ht : 0 < t) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (he : ε ≤ p) (hx : (t : ℝ) ≤ k * p) :
    t * log p⁻¹ ≤ log ((1 - ε) * w t k) := by
  have ht' : (0 : ℝ) < t := by positivity
  have hk : t ≤ k := by
    exact_mod_cast hx.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h₁ : p⁻¹ ≤ (k : ℝ) / t := by
    rwa [← one_div, div_le_div_iff₀ hp ht', one_mul]
  have h₂ := (pow_le_pow_left₀ (by positivity) h₁ t).trans (choose_ratio ht hk)
  have h₃ : (3 : ℝ) ≤ 3 ^ t := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) ht
  have hu : p⁻¹ ^ t ≤ (1 - ε) * w t k := by
    rw [w, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    refine h₂.trans (le_mul_of_one_le_left (by positivity) ?_)
    nlinarith
  have hh := log_le_log (by positivity) hu
  rwa [log_pow] at hh

private theorem entropy_slack {x L v : ℝ} (hr : 0 < r) (hL : 0 < L) (hg : 0 < g)
    (hx : 1 ≤ x * g) (hv : (x - 1) * L ≤ v) (hu : 1 ≤ x)
    (hb : r * log 2 ≤ (1 + g) * x * L) :
    log 2 - v / r ≤ 2 * g := by
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have h₂' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hv' : 0 ≤ v := (mul_nonneg (sub_nonneg.mpr hu) hL.le).trans hv
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  rcases le_total (log 2) (2 * g) with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)).trans hv'
  have h₁ : (log 2 - 2 * g) * ((1 + g) * x) ≤ (x - 1) * log 2 := by
    have hh : (log 2 - 2 * g) * (1 + g) ≤ log 2 - g * log 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hx h₂.le,
      mul_le_mul_of_nonneg_right hh (zero_le_one.trans hu)]
  apply le_of_mul_le_mul_right _ h₂
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right h₁ hL.le, mul_le_mul_of_nonneg_right hv h₂.le]

/-- The square root comes from the entropy cost of one biased bit. -/
theorem mean_budget (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1 / 2) (he : ε ≤ p)
    (hL : 1 ≤ log p⁻¹) (hx : log p⁻¹ ≤ k * p) (hg : 1 / log p⁻¹ ≤ g) (hg' : g ≤ 1)
    (hb : r * log 2 ≤ (1 + g) * (k * p) * log p⁻¹) :
    budget k ⌊k * p⌋₊ r 2 ε ≤ 4 * √g := by
  have hl := zero_lt_one.trans_le hL
  have hg₀ : 0 < g := lt_of_lt_of_le (by positivity) hg
  have hx' := hL.trans hx
  let t := ⌊k * p⌋₊
  have ht : 0 < t := Nat.le_floor (by simpa)
  have ht₁ : (t : ℝ) ≤ k * p := Nat.floor_le (by positivity)
  have ht₂ : k * p < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : 1 ≤ k * p * g := by
    rw [mul_comm _ g]
    exact ((div_le_iff₀ hl).mp hg).trans (mul_le_mul_of_nonneg_left hx hg₀.le)
  have hv := (mul_le_mul_of_nonneg_right (by linarith : k * p - 1 ≤ t) hl.le).trans
    (layer_log ht hp hp' he ht₁)
  have hh := entropy_slack hr hl hg₀ hs hv hx' hb
  have h₁ : √(2 * (log 2 - log ((1 - ε) * w t k) / r)) ≤ 2 * √g := by
    rw [sqrt_le_iff, mul_pow, sq_sqrt hg₀.le]
    exact ⟨by positivity, by linarith only [hh]⟩
  have h₂ : (2 : ℝ)⁻¹ ^ t ≤ g := by
    have ht' : (t : ℝ) + 1 ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
    rw [inv_pow, ← one_div]
    exact (one_div_le_one_div_of_le hl (hx.trans (ht₂.le.trans ht'))).trans hg
  have h₃ : ε ≤ g := by
    refine he.trans (le_trans ?_ hg)
    rw [le_div_iff₀ hl, mul_comm, ← le_div_iff₀ hp, one_div]
    linarith only [log_le_sub_one_of_pos (inv_pos.mpr hp)]
  have h₄ : g ≤ √g := le_sqrt_of_sq_le (by nlinarith)
  unfold budget
  unfold t at *
  linarith only [h₁, h₂, h₃, h₄]

/-- A numerical interface for variable-length codes. `H u` counts
all the measured checks of weight at least `u`. -/
structure RowTest (k r : ℕ) (p : ℝ) (H : ℝ → ℕ) : Prop extends LayerTest k r p where
  quantile : ∀ {g b u : ℝ}, p ≤ 1 / 2 → 1 ≤ log p⁻¹ → log p⁻¹ ≤ k * p →
    1 / log p⁻¹ ≤ g → g ≤ 1 → r * log 2 ≤ (1 + g) * (k * p) * log p⁻¹ →
    0 ≤ b → 0 ≤ u → 4 * (p * u) * (1 + b / (k * p)) ≤ (3 - 5 * p) * b →
    r * (1 - 4 * √g * exp b) ≤ H u

/-- **Finite weight distribution test.** It applies to any list
giving a reliable memory with positive payload. -/
theorem Reliable.rowTest {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq B]
    {S : StabCode ι} {M : κ → Pauli ι} {block : J → B}
    (hr : Reliable S M block p ε) (hM : S.IsGeneratedBy M) (hk : 0 < S.numLogical)
    (hp : 0 < p) (hp' : p ≤ 1) (he : ε < 1) (ha : ε < Fintype.card J * p) :
    RowTest S.numLogical S.rank p (heavy M) := by
  have ht := hr.layerTest hM hk hp hp' he ha
  refine ⟨ht, ?_⟩
  intro g b u hp₂ hL hx hg hg' hb hb₀ hu₀ hu
  let x := S.numLogical * p
  let t := ⌊x⌋₊
  have hx' := hL.trans hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx'
  have ht₀ : 0 < t := Nat.le_floor (by simpa using hx')
  have htx : (t : ℝ) ≤ x := Nat.floor_le hx₀.le
  have htk : t ≤ S.numLogical := by
    exact_mod_cast htx.trans (mul_le_of_le_one_right (by positivity) hp')
  have hε : ε / Fintype.card J < p := (div_lt_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have hw' : (3 - 5 * p) * S.numLogical ≤ width S.numLogical t 2 := by
    unfold width
    unfold x at htx
    linarith only [htx]
  have hw : 0 < width S.numLogical t 2 :=
    (mul_pos (by linarith) (by positivity)).trans_le hw'
  have hd : 4 * u * (t + b) ≤ width S.numLogical t 2 * b := by
    have hh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) S.numLogical)
    have hh' : p * u * (b / x) * S.numLogical = u * b := by unfold x; field_simp
    change 4 * (p * u) * (1 + b / x) * _ ≤ _ at hh
    unfold x at htx hh hh'
    linarith only [hh, hh', mul_le_mul_of_nonneg_left htx hu₀,
      mul_le_mul_of_nonneg_right hw' hb₀]
  have hh := (hr.reads_mean hM hp.le hp' he htx).heavy hM ht₀ htk
    (hε.trans_le hp') ht.rank (by norm_num : (0 : ℝ) < 2) hw hb₀ hd
  have h₁ := mean_budget ht.rank hp hp₂ hε.le hL hx hg hg' hb
  refine le_trans ?_ hh
  gcongr

end StabCode.Memory
