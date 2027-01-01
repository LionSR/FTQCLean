/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.PeakTest
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Lower

/-!
# A sharp finite price test below the peak

For `ρ` units saved from `3t+1` the square of the correction
has a lower bound `63(k-t²)+(56+42ρ)t-7ρ²`. In three times
the premium the additive loss is `48+9ρ+⌊3ρ²/(2t)⌋`.
The argument applies even when only one resource is capped.
-/

namespace StabCode.Work

/-- Demand when `ρ` fewer interactions than `3t+1`
are allowed at the busiest qubit. -/
def peakDemand (k ρ : ℕ) := 63 * (k - k.sqrt ^ 2) + (56 + 42 * ρ) * k.sqrt

/-- Allow for the small quadratic displacement of the largest class. -/
def shiftCost (t ρ : ℕ) := 8 + 3 * ρ ^ 2 / (2 * t)

variable {k e ρ y : ℕ}

private theorem residual (k : ℕ) : k - k.sqrt ^ 2 ≤ 2 * k.sqrt :=
  Nat.sub_le_iff_le_add.mpr (by nlinarith only [Nat.lt_succ_sqrt' k])

theorem peakDemand_upper (k ρ : ℕ) : peakDemand k ρ ≤ (182 + 42 * ρ) * k.sqrt := by
  unfold peakDemand
  rw [add_mul, add_mul]
  have := residual k
  omega

theorem peak_demand_small (hk : 65536 + 4200 * ρ ≤ k.sqrt) (hy : y ^ 2 ≤ peakDemand k ρ) :
    10 * y ≤ k.sqrt := by
  by_contra! ha
  nlinarith only [Nat.pow_lt_pow_left ha (by decide : 2 ≠ 0), peakDemand_upper k ρ,
    hy, Nat.mul_le_mul_right k.sqrt hk, Nat.zero_le k.sqrt]

private theorem charge_small (hk : 65536 + 5500 * ρ ≤ k.sqrt) (hy : y ^ 2 ≤ peakDemand k ρ) :
    11 * (y + 312) ≤ k.sqrt := by
  have ht := hy.trans (peakDemand_upper _ _)
  by_contra! hn
  have hl : k.sqrt - 3432 < 11 * y := by omega
  have hh := Nat.sub_add_cancel (show 3432 ≤ k.sqrt by omega)
  nlinarith only [ht, Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0),
    congrArg (· ^ 2) hh, hh, Nat.mul_le_mul_right k.sqrt hk, hk, Nat.zero_le ρ,
    Nat.zero_le (ρ * k.sqrt)]

theorem PeakShift.shift_bounds {t : ℕ} (ht : 65536 + 4200 * ρ ≤ t) :
    let c := shiftCost t ρ
    8 ≤ c ∧ 100 * c ≤ 800 + ρ ∧ 14 * t + 3 * ρ ^ 2 ≤ 2 * t * c := by
  intro c
  let a := 3 * ρ ^ 2 / (2 * t)
  have h₀ : 2 * t * a ≤ 3 * ρ ^ 2 := Nat.mul_div_le _ _
  have h₁ : 3 * ρ ^ 2 < 2 * t * (a + 1) := by
    have hu := Nat.mod_lt (3 * ρ ^ 2) (show 0 < 2 * t by omega)
    have he : 2 * t * a + 3 * ρ ^ 2 % (2 * t) = 3 * ρ ^ 2 := Nat.div_add_mod _ _
    rw [mul_add, mul_one]
    omega
  have hl : 100 * a ≤ ρ := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    nlinarith only [h₀, Nat.mul_le_mul_right ρ ht, Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]
  change 8 ≤ 8 + a ∧ 100 * (8 + a) ≤ _ ∧ _ ≤ 2 * t * (8 + a)
  exact ⟨by omega, by omega, by linarith only [h₁]⟩

private theorem shift_width {t c : ℕ} (ht : 65536 + 4200 * ρ ≤ t)
    (hv : 100 * c ≤ 800 + ρ) :
    105 * c ^ 2 + 336 * c * ρ + 56 * c ≤ 4 * ρ ^ 2 + t := by
  nlinarith only [Nat.pow_le_pow_left hv 2, Nat.mul_le_mul_right ρ hv, hv, ht,
    Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]

theorem PeakShift.price_test {c g M N : ℕ} (hk : 65536 + 4200 * ρ ≤ k.sqrt)
    (hl : 8 ≤ c) (hv : 100 * c ≤ 800 + ρ) (hu : 14 * k.sqrt + 3 * ρ ^ 2 ≤ 2 * k.sqrt * c)
    (he : 23 * k.sqrt + y = 3 * e + 40 + 9 * ρ + c)
    (hy : 48 ≤ y) (hn : 7 * ρ ^ 2 + y ^ 2 < peakDemand k ρ)
    (hw : (252 + (18 + 6 * g) ^ 2) * M + 21 * (16 * (ρ + c) + 8 * ρ) +
      2 * (18 + 6 * g) * (2 * y - 74 + 132) + (1008 + 336 * g) < 168 * k.sqrt)
    (hd : (28 + (18 + 6 * g) ^ 2) * N + 2 * (18 + 6 * g) * (2 * y - 74) + (2496 + 888 * g) ≤
      56 * (3 * k.sqrt + 1 - ρ)) :
    PeakShift k e ρ (ρ + c) (2 * y - 74) g M N := by
  have hh := peak_demand_small hk (show y ^ 2 ≤ peakDemand k ρ by omega)
  have hx := shift_width hk hv
  have hr := residual k
  have ht := Nat.sub_add_cancel (show 74 ≤ 2 * y by omega)
  have hU := Nat.sub_add_cancel (show ρ ≤ 3 * k.sqrt + 1 by omega)
  refine ⟨by linarith only [he, hU, ht], ?_, hw, hd⟩
  unfold peakDemand at hn
  nlinarith only [ht, congrArg (· ^ 2) ht, hn, he, hh, hx, hu, hr, hk, hl,
    Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]

private theorem cap_test {c : ℕ} (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hl : 8 ≤ c) (hv : 100 * c ≤ 800 + ρ) (hu : 14 * k.sqrt + 3 * ρ ^ 2 ≤ 2 * k.sqrt * c)
    (he : 23 * k.sqrt + y = 3 * e + 40 + 9 * ρ + c)
    (hy : 48 ≤ y) (hn : 7 * ρ ^ 2 + y ^ 2 < peakDemand k ρ) :
    PeakTest k e ρ (ρ + c) (2 * y - 74) := by
  have hh := charge_small hk (show y ^ 2 ≤ peakDemand k ρ by omega)
  have hs : 11 * slack k e ≤ k.sqrt := by unfold slack; omega
  have ht := Nat.sub_add_cancel (show 74 ≤ 2 * y by omega)
  have hU := Nat.sub_add_cancel (show ρ ≤ 3 * k.sqrt + 1 by omega)
  have p : PeakShift k e ρ (ρ + c) (2 * y - 74) 0 (2 * slack k e + 291) (slack k e + 1) :=
    PeakShift.price_test
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 4200 ≤ 5500)) _).trans hk)
      hl hv hu he hy hn
      (by norm_num; linarith only [hs, hh, hk, hv, ht, Nat.zero_le ρ])
      (by norm_num; linarith only [hs, hh, hk, hU, ht, Nat.zero_le ρ])
  exact ⟨hs, p.charge, p.cut, p.width, p.load⟩

theorem PeakShift.cap_fails {c : ℕ} (hk : 65536 + 4200 * ρ ≤ k.sqrt)
    (hl : 8 ≤ c) (he : 23 * k.sqrt + y = 3 * e + 40 + 9 * ρ + c)
    (hy : 48 ≤ y) (hn : 7 * ρ ^ 2 + y ^ 2 < peakDemand k ρ) :
    ¬HasEdges k e ρ (2 * y - 74) := by
  intro hc
  have ht := Nat.sub_add_cancel (show 74 ≤ 2 * y by omega)
  have hu := Nat.sub_add_cancel (show ρ ≤ 3 * k.sqrt + 1 by omega)
  unfold peakDemand at hn
  dsimp only [HasEdges] at hc
  nlinarith only [hc, hn, he, ht, hu, hl, Nat.zero_le ρ, Nat.sub_add_cancel (Nat.sqrt_le' k),
    congrArg (· ^ 2) ht, congrArg (· ^ 2) hu, congrArg (· * ρ) hu]

/-- The lower bound in squared form with the full dependence
on the saving and on the position between squares. -/
theorem peak_square {n : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ 3 * k.sqrt + 1 - ρ)
    (hx : 65536 + 5500 * ρ ≤ k.sqrt) :
    23 * k.sqrt ≤ 3 * e ∧ peakDemand k ρ ≤
      7 * ρ ^ 2 + (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2 := by
  have hp : 0 < k := by have := Nat.sqrt_le_self k; omega
  have hfit : Fits k n e := ⟨n, by omega, of_rows hm hd hk hg⟩
  have hh : 23 * k.sqrt ≤ 3 * e := by
    have := hfit.premium_le
    have := premium_fourth_lower k
    have : 514 ≤ (14 * k.sqrt - 1).sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  refine ⟨hh, ?_⟩
  by_contra! hn
  obtain ⟨hl, hv, hu⟩ := PeakShift.shift_bounds (by omega : 65536 + 4200 * ρ ≤ k.sqrt)
  have he := Nat.add_sub_of_le (show 23 * k.sqrt ≤ 3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ
    by omega)
  have p := cap_test hx hl hv hu he (by omega) hn
  obtain ⟨_, _, _, _, _, _, _, h, hc, _⟩ := capped_profile hm hd hk hg ht hp p.high
  exact PeakShift.cap_fails (by omega) hl he (by omega) hn (p.edges h hc)

/-- The uniform construction range lies inside the wider
range of the lower bound. -/
theorem peak_size {t : ℕ} (ht : 65536 * (ρ + 1) ≤ t) :
    65536 + 5500 * ρ ≤ t := by
  rw [mul_add, mul_one, add_comm] at ht
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right ρ (by decide : 5500 ≤ 65536)) _).trans ht

theorem price_of_peak_square (hx : 65536 + 4200 * ρ ≤ k.sqrt)
    (he : 23 * k.sqrt ≤ 3 * e) (hh : peakDemand k ρ ≤
      7 * ρ ^ 2 + (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2) :
    23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤ 3 * e + 48 + 10 * ρ := by
  let u := 3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt
  let v := 3 * e + 48 + 10 * ρ - 23 * k.sqrt
  obtain ⟨hl, hc, _⟩ := PeakShift.shift_bounds hx
  have hu : 9 * ρ ≤ u := by unfold u; omega
  have hv : 2 * u + ρ ≤ 2 * v := by unfold u v; omega
  have hw : 7 * ρ ^ 2 + u ^ 2 ≤ v ^ 2 := by
    nlinarith only [Nat.pow_le_pow_left hv 2, Nat.mul_le_mul_left ρ hu, Nat.zero_le (ρ ^ 2)]
  have hp : 0 < peakDemand k ρ := Nat.add_pos_right _ (Nat.mul_pos
    (by omega : 0 < 56 + 42 * ρ) (by omega : 0 < k.sqrt))
  have hh' := hh.trans hw
  have : (peakDemand k ρ - 1).sqrt < v := Nat.sqrt_lt'.mpr (by omega)
  unfold v at this
  omega

/-- Simpler integer form. Rounding up the root costs at most
one additional unit of charge per unit of peak saving. -/
theorem peak_lower {n : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ 3 * k.sqrt + 1 - ρ)
    (hx : 65536 + 5500 * ρ ≤ k.sqrt) :
    23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤ 3 * e + 48 + 10 * ρ := by
  obtain ⟨he, hh⟩ := peak_square hm hd hk hg ht hx
  exact price_of_peak_square (by omega) he hh

end StabCode.Work
