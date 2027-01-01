/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Hamming.InterleavedFrontier
import FTQCLean.Codes.Quantum.Hamming.InterleavedLength

/-!
# Block size with logarithmic component length

New finite bounds on the smallest possible block for fixed positive
encoded rate with component lengths linear in the number of distance
bits `L = ⌈log₂ D⌉`. Every such interleaving needs at least
`L log₂ L - O(L log log L)` bits of log length. The matching leading
term is achieved with Iceberg layers alone.
-/

namespace CSSCode.Length

variable {A c D L m n k : ℕ}

/-- **Block size converse.** Here `A` bounds component length per
distance bit, and `c` bounds redundant sites per logical qubit.
The leading term has coefficient one for every fixed `A,c`. -/
theorem log_lower (hP : InterleavedParameters m D D n k) (hk : 0 < k)
    (hL : L = Nat.clog 2 D) (hm : 1 ≤ m) (hcap : m ≤ A * L) (hr : n - k ≤ c * k) :
    L * Nat.log 2 L ≤ Nat.log 2 n +
      L * ((A * c + 1) * (Nat.clog 2 (Nat.log 2 L + 1) + 1)) := by
  let w := Nat.log 2 L
  let v := Nat.clog 2 (w + 1)
  let h := w - v
  have hw : w ≤ h + (v + 1) := by omega
  have he : h * L ≤ Nat.log 2 n + A * L * (v + 1) * c := by
    by_cases hz : h = 0
    · simp [hz]
    have hln : L ≠ 0 := by intro h0; simp [h0] at hcap; omega
    have hc : cost h m ≤ A * L * (v + 1) := by
      apply max_le
      · have hh : h ≤ 2 ^ v :=
          (show h ≤ w + 1 by omega).trans (Nat.le_pow_clog (by decide) _)
        have h1 : h * 2 ^ h ≤ L := calc
          _ ≤ 2 ^ v * 2 ^ h := Nat.mul_le_mul_right _ hh
          _ = 2 ^ w := by rw [← pow_add, show v + h = w by omega]
          _ ≤ L := Nat.pow_log_le_self _ hln
        have hA : 1 ≤ A := Nat.pos_of_mul_pos_right (hm.trans hcap)
        exact h1.trans ((Nat.le_mul_of_pos_left L hA).trans
          (Nat.le_mul_of_pos_right _ (by omega)))
      · exact Nat.mul_le_mul hcap (Nat.add_le_add_right
          (Nat.clog_mono_right 2 (by omega : h + 1 ≤ w + 1)) 1)
    have h0 := lower hP hm (Nat.pos_of_ne_zero hz)
    rw [← hL] at h0
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_add]
    exact h0.trans (Nat.add_le_add le_rfl ((Nat.mul_le_mul hc hr).trans_eq (by ring)))
  calc
    _ ≤ L * (h + (v + 1)) := Nat.mul_le_mul_left _ hw
    _ = h * L + L * (v + 1) := by ring
    _ ≤ _ := by
      change _ ≤ Nat.log 2 n + L * ((A * c + 1) * (v + 1))
      linarith

/-- Full block length for the simple fixed-rate construction. -/
def size (c L : ℕ) := (2 * c * L) ^ L

/-- Number of encoded qubits in that block. -/
def capacity (c L : ℕ) := (2 * c * L - 2) ^ L

/-- A concrete memory with component length `2cL`, distance at least
`D` and rate at least `1 - 1/c`. -/
theorem feasible (hc : 2 ≤ c) (hD : 2 ≤ D) (hL : L = Nat.clog 2 D) :
    InterleavedParameters (2 * c * L) D D (size c L) (capacity c L) ∧
    0 < capacity c L ∧ (c - 1) * size c L ≤ c * capacity c L := by
  have hl : 0 < L := hL.symm ▸ Nat.clog_pos (by decide : 1 < 2) hD
  have hm : 4 ≤ 2 * c * L := by nlinarith
  have he : Even (2 * c * L) := by rw [mul_assoc]; exact even_two_mul _
  refine ⟨?_, pow_pos (by omega) _, ?_⟩
  · have h := Width.mixed_attains (a := D) (b := D) hm he L 0 0 (by omega) (by omega)
    simpa [size, capacity] using h
  · let M : ℝ := 2 * (c : ℝ) * L
    have hm' : 4 ≤ M := by unfold M; exact_mod_cast hm
    have hb := one_add_mul_le_pow (a := -(2 / M)) (by
      rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
      linarith) L
    have hleft : 1 + (L : ℝ) * -(2 / M) = ((c : ℝ) - 1) / c := by
      unfold M
      field_simp
      ring
    have hright : 1 + -(2 / M) = (M - 2) / M := by field_simp; ring
    rw [hleft, hright, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (c : ℝ)]
      at hb
    have hgoal : (↑((c - 1) * size c L) : ℝ) ≤ ↑(c * capacity c L) := by
      unfold size capacity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ c),
        Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ 2 * c * L)]
      unfold M at hb
      push_cast
      exact hb
    exact_mod_cast hgoal

/-- The construction uses no more than `L log₂ L + O(L)` bits of log length. -/
theorem log_upper (c L : ℕ) :
    Nat.log 2 (size c L) ≤ L * (Nat.log 2 L + (Nat.clog 2 (2 * c) + 1)) := by
  refine (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow ?_)
  rw [mul_comm L, pow_mul]
  apply Nat.pow_le_pow_left
  rw [show Nat.log 2 L + (Nat.clog 2 (2 * c) + 1) =
    Nat.clog 2 (2 * c) + (Nat.log 2 L + 1) by omega, pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.lt_pow_succ_log_self (by decide) L).le

end CSSCode.Length
