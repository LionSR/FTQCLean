/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageBlocks
import Mathlib.Data.Nat.Log

/-!
# Sizing toric memories under leakage

An integer certificate for the finite-size theorems in `LeakageBlocks`. Given an
upper bound `u/v < 1` on the Peierls ratio, `sideFor` computes
the least side certified for failure probability at most `2⁻ᵏ` in `m = ⌈T/ℓ⌉`
blocks of time. All certificate comparisons use natural numbers. The search
retains the full exponential dependence on the noise, without rounding the
number of bits gained per unit of distance.
-/

open Filter

namespace Toric.Extraction.Leakage

variable {L T ℓ m k u v : ℕ} {p pL : ℝ}

theorem compressedRatio_le (hp : 0 ≤ p) (hpL : 0 ≤ pL) (ℓ : ℕ) :
    compressedRatio ℓ p pL ≤ 220000 * blockRate ℓ p pL := by
  have hq : 0 ≤ blockRate ℓ p pL := by unfold blockRate; positivity
  unfold compressedRatio
  calc
    _ = (2 * Real.exp 1 ^ 3 * 74 ^ 2) * blockRate ℓ p pL := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hq
      have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
      linarith

theorem blockRatio_le (hp : 0 ≤ p) (hpL : 0 ≤ pL) (ℓ : ℕ) :
    blockRatio ℓ p pL ≤ 161850 * blockRate ℓ p pL := by
  have hq : 0 ≤ blockRate ℓ p pL := by unfold blockRate; positivity
  unfold blockRatio
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hq
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  linarith

/-- Exact integer test for the finite-size bound with ratio `u/v`. -/
def Fits (u v m k L : ℕ) : Prop :=
  2 ≤ L ∧ L * m * 2 ^ k * v * u ^ ((L + 3) / 4) ≤
    100 * (v - u) * v ^ ((L + 3) / 4)

instance : Decidable (Fits u v m k L) := by unfold Fits; infer_instance

private theorem fits_iff (huv : u < v) :
    Fits u v m k L ↔ 2 ≤ L ∧
      (L : ℝ) * m * 2 ^ k * v * ((u : ℝ) / v) ^ ((L + 3) / 4) ≤ 100 * ((v : ℝ) - u) := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  rw [Fits, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← Nat.cast_sub huv.le]
  norm_cast

/-- A rate at most a proper fraction `u / v` is below one. -/
theorem lt_one_of_le_natCast_div {r : ℝ} (huv : u < v) (hr : r ≤ (u : ℝ) / v) : r < 1 := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  exact hr.trans_lt ((div_lt_one hv).mpr (by exact_mod_cast huv))

/-- Soundness of the integer test. -/
theorem Fits.bound (fit : Fits u v m k L) (huv : u < v) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (u : ℝ) / v) :
    (L : ℝ) * m / 100 * r ^ ((L + 3) / 4) / (1 - r) ≤ 1 / 2 ^ k := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hs : (L : ℝ) * m * 2 ^ k * v * r ^ ((L + 3) / 4) ≤ 100 * ((v : ℝ) - u) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr _) (by positivity)).trans
      ((fits_iff huv).mp fit).2
  rw [div_le_div_iff₀ (sub_pos.mpr (lt_one_of_le_natCast_div huv hr)) (by positivity), one_mul]
  apply le_of_mul_le_mul_left _ hv
  linarith [(le_div_iff₀ hv).mp hr]

private theorem exists_fit (huv : u < v) (m k : ℕ) : ∃ L, Fits u v m k L := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hdiff : 0 < (v : ℝ) - u := sub_pos.mpr (by exact_mod_cast huv)
  have hr := lt_one_of_le_natCast_div huv (le_refl ((u : ℝ) / v))
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show 0 ≤ (u : ℝ) / v by positivity) hr).const_mul (4 * (m : ℝ) * 2 ^ k * v)
  rw [mul_zero] at ht
  obtain ⟨n, hn, h⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 100 * ((v : ℝ) - u) by positivity)))).exists
  refine ⟨4 * n, (fits_iff huv).mpr ⟨by omega, ?_⟩⟩
  rw [show (4 * n + 3) / 4 = n by omega]
  push_cast
  exact le_trans (le_of_eq (by ring)) h.le

/-- Smallest side satisfying `Fits`, computable from an upper bound `u/v < 1`
on the ratio, a number of time blocks and an error exponent.
Minimality is relative to this sufficient test. -/
def sideFor (u v m k : ℕ) (huv : u < v) : ℕ := Nat.find (exists_fit huv m k)

theorem sideFor_fits (huv : u < v) (m k : ℕ) : Fits u v m k (sideFor u v m k huv) :=
  Nat.find_spec (exists_fit huv m k)

theorem sideFor_min (huv : u < v) (fit : Fits u v m k L) : sideFor u v m k huv ≤ L :=
  Nat.find_min' (exists_fit huv m k) fit

/-- Smallest legal side having `d` as its rounded-up quarter distance, for `d ≥ 1`. -/
def side (d : ℕ) := max 2 (4 * d - 3)

theorem side_quarter {d : ℕ} (hd : 1 ≤ d) : (side d + 3) / 4 = d := by unfold side; omega

/-- No minimizer lies in the interior of a plateau. The linear prefactor
increases there and the exponent stays fixed. -/
theorem sideFor_eq_side (huv : u < v) (m k : ℕ) :
    sideFor u v m k huv = side ((sideFor u v m k huv + 3) / 4) := by
  let L := sideFor u v m k huv
  obtain ⟨hL,h⟩ := sideFor_fits huv m k
  have hs : side ((L + 3) / 4) ≤ L := by unfold side L; omega
  refine le_antisymm (sideFor_min huv ⟨le_max_left _ _, ?_⟩) hs
  rw [side_quarter (by omega : 1 ≤ (L + 3) / 4)]
  exact le_trans (by gcongr) h

/-- Sufficient side at `b` or more bits of suppression per four sites.
Here `n = k + ⌈log₂ m⌉`. The correction to `n` is logarithmic in `n`. -/
def sideBound (m k b : ℕ) : ℕ :=
  let n := k + Nat.clog 2 m
  side (max 1 ((n + Nat.clog 2 (n + 1) - 2 + b - 1) / b))

private theorem fits_of_bits {b d : ℕ} (hb : 1 ≤ b)
    (hbits : u * 2 ^ b ≤ v) (hd : 1 ≤ d)
    (budget : 8 * d * m * 2 ^ k ≤ 100 * 2 ^ (b * d)) :
    Fits u v m k (side d) := by
  refine ⟨le_max_left _ _, ?_⟩
  rw [side_quarter hd]
  have h2 : 2 * u ≤ v := by
    have h : 2 ^ (1 : ℕ) ≤ (2 : ℕ) ^ b := Nat.pow_le_pow_right (by decide) hb
    rw [mul_comm]
    exact (Nat.mul_le_mul_left u h).trans hbits
  have h : side d * m * 2 ^ k * v ≤ 100 * (v - u) * 2 ^ (b * d) := by
    calc
      _ ≤ (4 * d) * m * 2 ^ k * (2 * (v - u)) := by
        have hside : side d ≤ 4 * d := by unfold side; omega
        have hv : v ≤ 2 * (v - u) := by omega
        gcongr
      _ = 8 * d * m * 2 ^ k * (v - u) := by ring
      _ ≤ 100 * 2 ^ (b * d) * (v - u) := Nat.mul_le_mul_right _ budget
      _ = _ := by ring
  calc
    _ ≤ 100 * (v - u) * 2 ^ (b * d) * u ^ d := Nat.mul_le_mul_right _ h
    _ = 100 * (v - u) * (u * 2 ^ b) ^ d := by rw [pow_mul, mul_pow u]; ring
    _ ≤ _ := by gcongr

/-- Explicit logarithmic upper bound for the search. Every additional
certified bit per four sites divides the leading side cost by the
corresponding factor. The bound includes rounding and the linear prefactor. -/
theorem sideFor_le_sideBound (huv : u < v) (m k : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hbits : u * 2 ^ b ≤ v) :
    sideFor u v m k huv ≤ sideBound m k b := by
  let n := k + Nat.clog 2 m
  let a := Nat.clog 2 (n + 1)
  let d := max 1 ((n + a - 2 + b - 1) / b)
  have hd : 1 ≤ d := le_max_left _ _
  have ha : a ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hceil : n + a ≤ b * d + 2 := by
    have h : (n + a - 2 + b - 1) / b < d + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    rw [Nat.div_lt_iff_lt_mul hb, add_mul, one_mul, mul_comm d] at h
    omega
  have hmax : d ≤ 2 * (n + 1) := by
    refine max_le (by omega) ?_
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
    have h := Nat.le_mul_of_pos_right (2 * (n + 1)) hb
    omega
  apply sideFor_min
  apply fits_of_bits hb hbits hd
  have hm : m * 2 ^ k ≤ 2 ^ n := by
    rw [mul_comm, show n = k + Nat.clog 2 m from rfl, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) m)
  calc
    _ = 8 * d * (m * 2 ^ k) := by ring
    _ ≤ 8 * (2 * (n + 1)) * 2 ^ n := by gcongr
    _ ≤ 8 * (2 * 2 ^ a) * 2 ^ n := by
      have : n + 1 ≤ 2 ^ a := Nat.le_pow_clog (by decide) _
      gcongr
    _ = 16 * 2 ^ (n + a) := by rw [pow_add]; ring
    _ ≤ 16 * 2 ^ (b * d + 2) := by gcongr
    _ ≤ 100 * 2 ^ (b * d) := by rw [pow_add]; omega

/-- The hardware cost counts all data and ancillary wires and is quadratic
in the explicit logarithmic side bound. -/
theorem wireCost_le (huv : u < v) (m k : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hbits : u * 2 ^ b ≤ v) :
    Fintype.card (Wire (sideFor u v m k huv)) ≤ 4 * sideBound m k b ^ 2 := by
  rw [card_wire]
  gcongr
  exact sideFor_le_sideBound huv m k hb hbits

/-- Certified memory sizing for the original decoder. A convenient rational
upper bound for the ratio is `220000 ((16ℓ + 2)p + 4ℓ pL)`. -/
theorem failureMass_le_of_fits (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    (hp : 0 ≤ p) (hpL : 0 ≤ pL) (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (huv : u < v) (hq : 220000 * blockRate ℓ p pL ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + ℓ - 1) / ℓ) k L) :
    Mechanism.failureMass fit.1 (footprint ℓ) A w ≤ 1 / 2 ^ k := by
  have hr := (compressedRatio_le hp hpL ℓ).trans hq
  exact (failureMass_le_compressed fit.1 hℓ A M w hw hexp hp hpL noise
    (lt_one_of_le_natCast_div huv hr)).trans (fit.bound huv
      (by unfold compressedRatio blockRate; positivity) hr)

/-- The same sizing test with a smaller coefficient for the block decoder. -/
theorem block_failureMass_le_of_fits (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    (hp : 0 ≤ p) (hpL : 0 ≤ pL) (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (huv : u < v) (hq : 161850 * blockRate ℓ p pL ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + ℓ - 1) / ℓ) k L) :
    Mechanism.failureMass fit.1 (blockFootprint ℓ) A w ≤ 1 / 2 ^ k := by
  have hr := (blockRatio_le hp hpL ℓ).trans hq
  exact (block_failureMass_le fit.1 hℓ A M w hw hexp hp hpL noise
    (lt_one_of_le_natCast_div huv hr)).trans (fit.bound huv
      (by unfold blockRatio blockRate; positivity) hr)

end Toric.Extraction.Leakage
