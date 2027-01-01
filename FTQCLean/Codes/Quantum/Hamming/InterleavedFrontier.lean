/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.InterleavedIceberg

/-!
# Exact rates with simultaneous caps on component size and block size

New finite tradeoff. For even `m ≥ 4`, choose component length at
most `m` and total physical length at most `N`. Write
`u = ⌈log₂ a⌉`, `v = ⌈log₂ b⌉` for sector requirements `a,b`.
Whenever `N ≥ m^max(u,v)`, put `t = min (u+v) ⌊log_m N⌋`.
The maximum rate is achieved at length `m^t`, with `u+v-t`
Iceberg layers and `2t-u-v` single-check layers. The converse
allows arbitrarily many layers of any smaller lengths.
-/

namespace CSSCode.Width

/-- Attainable rates with a physical block size limit. -/
def rates (m a b N : ℕ) : Set ℝ :=
  {r | ∃ n k, 0 < n ∧ n ≤ N ∧ InterleavedParameters m a b n k ∧ (k : ℝ) / n = r}

/-- Logical capacity at a point of the rate curve. Here `s` is the sum
of the two ceiling logarithms and `t` is the selected depth. -/
def logical (m s t : ℕ) := (m - 2) ^ (s - t) * (m - 1) ^ (2 * t - s)

/-- Depth of the rate-maximizing construction in the stated range. -/
def depth (m a b N : ℕ) := min (Nat.clog 2 a + Nat.clog 2 b) (Nat.log m N)

variable {m a b t N : ℕ}

theorem attainable (hm : 4 ≤ m) (he : Even m)
    (ht : max (Nat.clog 2 a) (Nat.clog 2 b) ≤ t) (ht' : t ≤ Nat.clog 2 a + Nat.clog 2 b) :
    InterleavedParameters m a b (m ^ t) (logical m (Nat.clog 2 a + Nat.clog 2 b) t) := by
  let w := Nat.clog 2 a + Nat.clog 2 b - t
  let x := t - Nat.clog 2 b
  let y := t - Nat.clog 2 a
  have h := mixed_attains (a := a) (b := b) hm he w x y (by omega) (by omega)
  rw [show w + (x + y) = t by omega,
    show x + y = 2 * t - (Nat.clog 2 a + Nat.clog 2 b) by omega] at h
  exact h

private theorem one_check (hm : 4 ≤ m) :
    (m : ℝ) * fullFactor m * perCheck m = ↑(m - 1 : ℕ) := by
  rw [mul_assoc, fullFactor_mul (by omega), mul_sub, mul_one,
    mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0), Nat.cast_sub (by omega), Nat.cast_one]

private theorem two_checks (hm : 4 ≤ m) :
    (m : ℝ) * fullFactor m * perCheck m ^ 2 = ↑(m - 2 : ℕ) := by
  have h : (0 : ℝ) < ↑(m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
  rw [sq, ← mul_assoc, one_check hm, perCheck, mul_sub, mul_one,
    mul_one_div_cancel h.ne', Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
  push_cast
  ring

/-- Equality in the width bound at each of the intermediate depths. -/
theorem ceiling_eq (hm : 4 ≤ m) (ht : max (Nat.clog 2 a) (Nat.clog 2 b) ≤ t)
    (ht' : t ≤ Nat.clog 2 a + Nat.clog 2 b) :
    ceiling m a b t = (logical m (Nat.clog 2 a + Nat.clog 2 b) t : ℝ) / (m ^ t : ℕ) := by
  let w := Nat.clog 2 a + Nat.clog 2 b - t
  let j := 2 * t - (Nat.clog 2 a + Nat.clog 2 b)
  rw [eq_div_iff (by positivity), logical, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    ← one_check hm, ← two_checks hm, ceiling]
  change _ = _ ^ w * _ ^ j
  conv_lhs =>
    rw [show t = w + j by omega, show Nat.clog 2 a + Nat.clog 2 b = 2 * w + j by omega]
  simp only [pow_add, pow_mul, mul_pow]
  ring

theorem greatest_at_depth (hm : 4 ≤ m) (he : Even m)
    (ht : max (Nat.clog 2 a) (Nat.clog 2 b) ≤ t) (ht' : t ≤ Nat.clog 2 a + Nat.clog 2 b)
    (hlo : m ^ t ≤ N) (hhi : N < m ^ (t + 1) ∨ t = Nat.clog 2 a + Nat.clog 2 b) :
    IsGreatest (rates m a b N) (ceiling m a b t) := by
  constructor
  · exact ⟨_, _, by positivity, hlo, attainable hm he ht ht', (ceiling_eq hm ht ht').symm⟩
  · rintro _ ⟨n, k, hn, hN, h, rfl⟩
    rw [div_le_iff₀ (by positivity), mul_comm]
    rcases hhi with hw | rfl
    · exact rate_bound h (by omega) hn (hN.trans_lt hw)
    · rw [ceiling, ← mul_pow, fullFactor_mul (by omega)]
      exact h.bound (by omega)

/-- **Maximum rate with a physical size cap**, for every even
component limit and every width at or above the all-paired endpoint. -/
theorem greatest_rate (hm : 4 ≤ m) (he : Even m)
    (hN : m ^ max (Nat.clog 2 a) (Nat.clog 2 b) ≤ N) :
    let s := Nat.clog 2 a + Nat.clog 2 b
    let t := depth m a b N
    IsGreatest (rates m a b N) ((logical m s t : ℝ) / (m ^ t : ℕ)) := by
  have hn : N ≠ 0 := (lt_of_lt_of_le (by positivity) hN).ne'
  have ht : max (Nat.clog 2 a) (Nat.clog 2 b) ≤ depth m a b N :=
    le_min (by omega) ((Nat.le_log_iff_pow_le (by omega : 1 < m) hn).mpr hN)
  have ht' : depth m a b N ≤ Nat.clog 2 a + Nat.clog 2 b := min_le_left _ _
  dsimp only
  rw [← ceiling_eq hm ht ht']
  apply greatest_at_depth hm he ht ht'
  · exact (Nat.le_log_iff_pow_le (by omega : 1 < m) hn).mp (min_le_right _ _)
  · unfold depth
    rcases le_total (Nat.clog 2 a + Nat.clog 2 b) (Nat.log m N) with h | h
    · exact Or.inr (min_eq_left h)
    · rw [min_eq_right h]
      exact Or.inl (Nat.lt_pow_succ_log_self (by omega) _)

end CSSCode.Width
