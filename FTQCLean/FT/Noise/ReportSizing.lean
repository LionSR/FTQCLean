/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.SparseReports

/-!
# Integer certificates for fixed report word lengths

These tests avoid constructing a powerset or even summing all shells
of a Hamming ball. A binomial coefficient uses only a falling factorial
of order the smaller argument. The tail tests use the factorial moment
of `SharpCount` in both directions.
-/

open IsLocalStochastic

namespace SparseReports

variable {X : Type*} [Fintype X] [DecidableEq X]
  {n b c j k t u v : ℕ} {q : ℝ}

/-- Evaluate a binomial coefficient in time proportional to `t`
arithmetic operations rather than recursing on `n`. -/
def binom (n t : ℕ) := n.descFactorial t / t.factorial

theorem binom_eq (n t : ℕ) : binom n t = n.choose t :=
  (Nat.choose_eq_descFactorial_div_factorial _ _).symm

/-- One-shell upper bound on the bit count. -/
theorem bits_le (ht : 2 * t ≤ n)
    (hb : (n + 1 - t) * binom n t ≤ (n + 1 - 2 * t) * 2 ^ b) :
    bits n t ≤ b := by
  rw [binom_eq] at hb
  exact Nat.clog_le_of_le_pow (Nat.le_of_mul_le_mul_left
    ((volume_mul_le n t).trans hb) (by omega))

theorem bits_gt (hb : 2 ^ b < binom n t) : b < bits n t := by
  rw [binom_eq] at hb
  by_contra! h
  exact hb.not_ge ((choose_le_volume n t).trans ((Nat.clog_le_iff_le_pow (by decide)).mp h))

private theorem order_eq (ht : t ≤ n) (hj : 1 ≤ j) (hu : u ≤ v) (hv : 1 ≤ v)
    (hl : u * (n + 1 - j) < (t + 1 - j) * v)
    (hr : (t - j) * v ≤ u * (n - j)) (hjt : j ≤ t) :
    Count.order n t (u / (v : ℝ)) = j := by
  have hp : (0 : ℝ) < v := by positivity
  have hq : (u : ℝ) / v ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hu)
  apply le_antisymm
  · rw [Count.order_le_iff ht hq, div_mul_eq_mul_div, le_div_iff₀ hp,
      ← Nat.cast_sub hjt, ← Nat.cast_sub (hjt.trans ht)]
    exact_mod_cast hr
  · by_contra! he
    have ha : Count.order n t (u / (v : ℝ)) ≤ j - 1 := by omega
    rw [Count.order_le_iff ht hq, div_mul_eq_mul_div, le_div_iff₀ hp,
      ← Nat.cast_sub (by omega : j - 1 ≤ t), ← Nat.cast_sub (by omega : j - 1 ≤ n),
      show t - (j - 1) = t + 1 - j by omega, show n - (j - 1) = n + 1 - j by omega] at ha
    exact hl.not_ge (by exact_mod_cast ha)

theorem bound_eq (n t j u v : ℕ) :
    Count.bound n t j (u / (v : ℝ)) =
      ((binom n j * u ^ j : ℕ) : ℝ) / ((binom t j * v ^ j : ℕ) : ℝ) := by
  rw [Count.bound, div_pow, ← mul_div_assoc, div_div, mul_comm ((v : ℝ) ^ j)]
  simp [binom_eq]

/-- Overflow mass at most `2⁻ᵏ`, for a cap of `t`. -/
def Tail (u v n t j k : ℕ) : Prop :=
  j ≤ t + 1 ∧ binom n j * u ^ j * 2 ^ k ≤ binom (t + 1) j * v ^ j

instance : Decidable (Tail u v n t j k) := by unfold Tail; infer_instance

theorem Tail.le (h : Tail u v n t j k) (hv : 1 ≤ v) :
    Count.bound n (t + 1) j (u / (v : ℝ)) ≤ 1 / 2 ^ k := by
  have hn : 0 < binom (t+1) j := by rw [binom_eq]; exact Nat.choose_pos h.1
  rw [bound_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h.2

theorem Code.Covers.of_test {C : Code X b} (hc : C.Covers t) (hv : 1 ≤ v)
    (hu : q ≤ (u : ℝ) / v) (ht : Tail u v (Fintype.card X) t j k) :
    C.Reliable q (1 / 2 ^ k) :=
  fun _ hw => hc.reliable ht.1 (ht.le hv) _ (hw.mono fun _ => hu)

/-- Certify that `b` bits cannot cover all the required mass of the
uniform `t`-sets. The two comparisons with `j` certify the sharp order. -/
def TooShort (u v n b t j k : ℕ) : Prop :=
  1 ≤ v ∧ u ≤ v ∧ 1 ≤ j ∧ j ≤ t ∧ t ≤ n ∧
  u * (n + 1 - j) < (t + 1 - j) * v ∧ (t - j) * v ≤ u * (n - j) ∧
  binom n j * u ^ j * 2 ^ k * 2 ^ b + binom t j * v ^ j * binom n t <
    binom n j * u ^ j * 2 ^ k * binom n t

instance : Decidable (TooShort u v n b t j k) := by unfold TooShort; infer_instance

private theorem impossible {a d N : ℕ} (hd : 0 < d)
    (hi : a * 2 ^ k * 2 ^ b + d * N < a * 2 ^ k * N)
    (he : ((a : ℝ) / d - 1 / 2 ^ k) * N ≤ (a : ℝ) / d * 2 ^ b) : False := by
  have h : (a : ℝ) * 2 ^ k * 2 ^ b + d * (N : ℝ) < (a : ℝ) * 2 ^ k * N := by exact_mod_cast hi
  field_simp at he
  linarith only [he,h]

/-- **Necessary word length for every encoder and decoder** which
reconstructs the flags with the stated local-stochastic guarantee. -/
theorem Code.Reliable.gt_of_test {C : Code X c}
    (hc : C.Reliable (u / (v : ℝ)) (1 / 2 ^ k))
    (test : TooShort u v (Fintype.card X) b t j k) : b < c := by
  obtain ⟨hv,hu,hj,hjt,ht,hl,hr,hi⟩ := test
  have hn : 0 < binom t j := by rw [binom_eq]; exact Nat.choose_pos hjt
  have hv' : (0 : ℝ) < v := by positivity
  have ha := hc.necessary ht (by positivity) ((div_le_one hv').mpr (by exact_mod_cast hu))
  dsimp only [Count.sharp] at ha
  rw [order_eq ht hj hu hv hl hr hjt, bound_eq, ← binom_eq _ t] at ha
  by_contra! h
  refine impossible (by positivity) hi (ha.trans ?_)
  gcongr
  norm_num

end SparseReports
