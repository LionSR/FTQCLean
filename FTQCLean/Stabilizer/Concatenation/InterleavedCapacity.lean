/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.InterleavedParity

/-!
# Exact maximum rate for CSS interleaving at bounded component length

New finite optimum. Let `m ≥ 2` bound the number of sites of each
component and set `s = ⌈log₂ a⌉ + ⌈log₂ b⌉`. Under sector distance
requirements `a,b`, the greatest encoded rate is `(1 - 1/m)^s`.
The shortest block at the optimum has `m^s` physical qubits.
For quantum distance `D`, take `a = b = D`.

This concerns storage using the interleaving operation of Yamasaki
and Koashi (arXiv:2207.08826v3). A check of an outer component can
become a high-weight physical operator after encoding.
-/

namespace CSSCode

/-- All attainable encoded rates at positive physical length. -/
def interleavedRates (m a b : ℕ) : Set ℝ :=
  {r | ∃ n k, 0 < n ∧ InterleavedParameters m a b n k ∧ (k : ℝ) / n = r}

variable {m a b n k : ℕ}

/-- The converse in physical and logical qubit counts. -/
theorem InterleavedParameters.bound (h : InterleavedParameters m a b n k) (hm : 2 ≤ m) :
    (k : ℝ) ≤ n * maxInterleavedRate m a b := by
  cases h with
  | code C f L hc hx hz => exact interleavedRateBound_iterate C f hm L hc a b hx hz

/-- Layers of complementary parity checks reach the required distances. -/
theorem parity_attains (hm : 2 ≤ m) (a b : ℕ) :
    let s := Nat.clog 2 a + Nat.clog 2 b
    InterleavedParameters m a b (m ^ s) ((m - 1) ^ s) := by
  let u := Nat.clog 2 a
  let v := Nat.clog 2 b
  choose lx lz f using fun i => (Parity.layer m u i).exists_isLogicalBasis
  obtain ⟨hn, hk, hx, hz⟩ := Parity.parameters f hm v
  change InterleavedParameters m a b (m ^ (u + v)) ((m - 1) ^ (u + v))
  rw [← hn, ← hk]
  refine .code (Parity.layer m u) f (u + v) (by simp) ?_ ?_
  · rw [← le_xDistance_iff, hx, Nat.cast_le]
    exact Nat.le_pow_clog (by decide) a
  · rw [← le_zDistance_iff, hz, Nat.cast_le]
    exact Nat.le_pow_clog (by decide) b

theorem maxInterleavedRate_eq (hm : 2 ≤ m) (a b : ℕ) :
    let s := Nat.clog 2 a + Nat.clog 2 b
    maxInterleavedRate m a b = (((m - 1) ^ s : ℕ) : ℝ) / (m ^ s : ℕ) := by
  dsimp only [maxInterleavedRate]
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one, ← div_pow,
    sub_div, div_self (by positivity)]

/-- **Exact maximum encoded rate**, attained for every length cap
and every pair of distance requirements. -/
theorem greatest_interleavedRate (hm : 2 ≤ m) (a b : ℕ) :
    IsGreatest (interleavedRates m a b) (maxInterleavedRate m a b) := by
  constructor
  · exact ⟨_, _, pow_pos (by omega) _, parity_attains hm a b,
      (maxInterleavedRate_eq hm a b).symm⟩
  · rintro _ ⟨n, k, hn, h, rfl⟩
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact h.bound hm

/-- **Exact block length cost of maximizing rate.** The denominator is
already reduced. Every code attaining the maximum has physical length
a multiple of the one in `parity_attains`. -/
theorem length_dvd_of_optimal (hm : 2 ≤ m) (hn : 0 < n)
    (h : (k : ℝ) / n = maxInterleavedRate m a b) :
    m ^ (Nat.clog 2 a + Nat.clog 2 b) ∣ n := by
  let s := Nat.clog 2 a + Nat.clog 2 b
  rw [maxInterleavedRate_eq hm a b, div_eq_div_iff (by positivity) (by positivity)] at h
  have hnat : k * m ^ s = (m - 1) ^ s * n := by exact_mod_cast h
  have hc : Nat.Coprime m (m - 1) :=
    (Nat.coprime_self_sub_right (by omega : 1 ≤ m)).mpr (by simp)
  exact (Nat.Coprime.pow s s hc).dvd_of_dvd_mul_left (hnat ▸ dvd_mul_left _ _)

/-- For ordinary distance both sector constraints are the same. -/
theorem greatest_distance_rate (hm : 2 ≤ m) (D : ℕ) :
    IsGreatest (interleavedRates m D D)
      ((1 - 1 / (m : ℝ)) ^ (2 * Nat.clog 2 D)) := by
  rw [two_mul]
  exact greatest_interleavedRate hm D D

end CSSCode
