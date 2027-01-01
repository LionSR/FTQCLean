/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Extraction

/-!
# Weighted routing clocks

For displacement proportional to duration to the power `e`, group `e` successive
binary routing scales into one timing class. The sum of the entire clock is bounded
by a constant times the duration at the largest scale. The same calculation covers
a speed limit (`e = 1`) and rest-to-rest acceleration scaling (`e = 2`).
-/

open Finset Matrix ConstantOverheadCSS

namespace AtomArray.Transport

variable {params : Params} {u v e s q : ℕ}

/-- A striped array with an entangling and a readout half-plane, so the same parameters
work at every block size. -/
structure Zoned (params : Params) : Prop where
  minSep : params.minSep = 1
  gate : 1 ≤ params.rGate2
  safe : params.rSafe2 < 9
  zone : ∀ p, params.zoneOf p = if p.2 < 0 then .readout else .entangle

/-- One timing class for each group of `e` binary coordinate bits. -/
def ticks (e s j : ℕ) : ℕ := s * 2 ^ (j / e)

/-- The same clock bounds the largest displacement of a switch, and the one-way trip to
readout when the bit index is the number of binary digits on the array side. -/
theorem ticks_limit (he : 0 < e) (hr : 6 * u * 2 ^ (e - 1) ≤ v * s ^ e) (j : ℕ) :
    2 * u * (3 * 2 ^ j) ≤ v * (ticks e s j) ^ e := by
  have hj : j ≤ e - 1 + j / e * e := by
    have h := Nat.lt_mul_div_succ j he
    rw [Nat.mul_add, mul_one, Nat.mul_comm e (j / e)] at h
    omega
  calc
    2 * u * (3 * 2 ^ j) = 6 * u * 2 ^ j := by ring
    _ ≤ 6 * u * 2 ^ (e - 1 + j / e * e) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj)
    _ = 6 * u * 2 ^ (e - 1) * (2 ^ (j / e)) ^ e := by rw [pow_add, pow_mul, ← mul_assoc]
    _ ≤ v * s ^ e * (2 ^ (j / e)) ^ e := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [ticks, mul_pow, mul_assoc]

theorem Zoned.array (h : Zoned params) (he : 0 < e) (hs : params.tMove ≤ s)
    (hr : 6 * u * 2 ^ (e - 1) ≤ v * s ^ e) (t : ℕ) :
    ArraySpec params t u (fun x ↦ v * x ^ e) (ticks e s) := by
  have clk (j : ℕ) : params.tMove ≤ ticks e s j ∧
      2 * u * (3 * 2 ^ j) ≤ v * ticks e s j ^ e :=
    ⟨hs.trans (Nat.le_mul_of_pos_right s (by positivity)), ticks_limit he hr j⟩
  refine ⟨⟨h.minSep, h.gate, h.safe, ?_, fun j _ ↦ clk j⟩, ?_, clk (t + 1)⟩
  · intro p hp
    simp only [square, mem_product, mem_Ico, Prod.snd_zero] at hp
    simp [h.zone, not_lt.mpr hp.2.1]
  · intro p hp
    simp only [square, mem_product, mem_Ico] at hp
    simp [h.zone, show p.2 < 0 by omega]

theorem ticks_sum (he : 0 < e) (s q : ℕ) :
    (∑ j ∈ range (e * q), ticks e s j) + e * s = e * s * 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hblock : ∑ i ∈ range e, ticks e s (e * q + i) = e * s * 2 ^ q := by
      rw [sum_congr (rfl : range e = range e) (g := fun _ ↦ s * 2 ^ q) (by
        intro i hi
        rw [ticks, Nat.mul_add_div he, Nat.div_eq_of_lt (mem_range.mp hi), add_zero])]
      simp [mul_assoc]
    rw [Nat.mul_succ, sum_range_add, hblock, pow_succ, ← mul_assoc]
    omega

/-- Duration of a single fully routed and returned CNOT layer in largest-scale units. -/
def layerScale (params : Params) (e s : ℕ) : ℕ :=
  48 * ((e + 1) * s) + 2 * s + params.tRydberg + 2 * params.tRaman

theorem layerTime_le (he : 0 < e) (params : Params) (s q : ℕ) :
    layerTime params (e * q) (ticks e s) ≤ layerScale params e s * 2 ^ q := by
  have h := ticks_sum he s q
  have hb := Nat.le_mul_of_pos_right
    (2 * s + params.tRydberg + 2 * params.tRaman) (Nat.one_le_pow q 2 (by decide))
  have hz : ticks e s 0 = s := by simp [ticks]
  have ht : ticks e s (e * q) = s * 2 ^ q := by rw [ticks, Nat.mul_div_cancel_left _ he]
  rw [layerTime, sum_range_succ, ht, hz]
  unfold layerScale
  rw [show 48 * ((e + 1) * s) + 2 * s + params.tRydberg + 2 * params.tRaman =
      48 * (e * s + s) + (2 * s + params.tRydberg + 2 * params.tRaman) by ring,
    add_mul, mul_assoc 48, add_mul]
  omega

/-- Duration constant for one round, independent of the block size. -/
def roundScale (params : Params) (e s S : ℕ) : ℕ :=
  S * layerScale params e s + (2 * params.tRaman + 6 * s + params.tMeasure)

theorem roundTime_le (he : 0 < e) (params : Params) (s S q : ℕ) :
    roundTime params (e * q) S (ticks e s) ≤ roundScale params e s S * 2 ^ q := by
  have ht : ticks e s (e * q + 1) ≤ 2 * (s * 2 ^ q) := by
    have hj := Nat.div_le_of_le_mul (show e * q + 1 ≤ e * (q + 1) by rw [Nat.mul_succ]; omega)
    refine (Nat.mul_le_mul_left s (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hz : ticks e s 0 = s := by simp [ticks]
  have hb := Nat.le_mul_of_pos_right
    (2 * params.tRaman + 2 * s + params.tMeasure) (Nat.one_le_pow q 2 (by decide))
  have hl := Nat.mul_le_mul_left S (layerTime_le he params s q)
  rw [roundTime, hz, roundScale,
    show 2 * params.tRaman + 6 * s + params.tMeasure =
      2 * params.tRaman + 2 * s + params.tMeasure + 4 * s by omega,
    add_mul, mul_assoc S, add_mul, mul_assoc 4]
  omega

end AtomArray.Transport
