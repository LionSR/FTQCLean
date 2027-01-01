/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.SumFreeBound
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# Sharp binary entropy coefficient for tri-colored matchings

The binary case of Blasiak et al., Theorem 4.14, followed by
taking Cartesian powers to remove the leading three. In particular
the finite bound admits a certificate in natural numbers alone.
-/

open Finset Real

namespace F2.Tricolor

/-- The optimal exponent per bit in natural units. -/
noncomputable def rate : ℝ := binEntropy (1 / 3)

theorem rate_pos : 0 < rate := binEntropy_pos (by norm_num) (by norm_num)

theorem rate_lt : rate < log 2 := by
  rw [← binEntropy_two_inv]
  exact binEntropy_strictMonoOn (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by norm_num)

theorem rate_eq : rate = log 3 - (2 / 3) * log 2 := by
  unfold rate binEntropy
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, inv_div, inv_div, div_one,
    log_div (by norm_num) (by norm_num)]
  ring

/-- Remove a fixed multiplicative loss from a bound valid for all powers. -/
theorem amplify {a b c : ℝ} (h : ∀ m : ℕ, m * a ≤ c + m * b) : a ≤ b := by
  by_contra! hh
  obtain ⟨m, hm⟩ := exists_nat_gt (c / (a - b))
  have := (div_lt_iff₀ (sub_pos.mpr hh)).mp hm
  linarith [h m]

theorem third_volume (n : ℕ) :
    ((∑ d ∈ range (n / 3 + 1), n.choose d : ℕ) : ℝ) ≤ exp (n * rate) := by
  have h := hammingBallCard_le_exp_qaryEntropy (n := n) (q := 2) (t := n / 3)
    (by decide) (by omega)
  rw [qaryEntropy_two] at h
  have ht : (((n / 3 : ℕ) : ℝ) / n) ≤ 1 / 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n / 3 * 3 ≤ n)
  have he : binEntropy (((n / 3 : ℕ) : ℝ) / n) ≤ rate :=
    binEntropy_strictMonoOn.monotoneOn ⟨by positivity, ht.trans (by norm_num)⟩
      (by constructor <;> norm_num) ht
  refine le_trans (b := (hammingBallCard 2 n (n / 3) : ℝ)) ?_
    (h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))))
  simp [hammingBallCard]

variable {I ρ : Type*} [Fintype I] [Fintype ρ] {x y z : I → ρ → F2}

/-- Binary case of Blasiak et al., Theorem 4.14. -/
theorem card_le_three (h : Tricolor x y z) :
    (Fintype.card I : ℝ) ≤ 3 * exp (Fintype.card ρ * rate) := by
  let a := Fintype.card ρ / 3 + 1
  have hi := h.volume_bound (a := a) (b := a) (c := a) (by unfold a; omega)
  have ht := third_volume (Fintype.card ρ)
  apply le_trans (Nat.cast_le.mpr hi)
  rw [Nat.cast_add, Nat.cast_add]
  unfold a
  linarith

/-- The exact exponential bound without a prefactor. -/
theorem log_bound (h : Tricolor x y z) :
    log (Fintype.card I) ≤ Fintype.card ρ * rate := by
  rcases isEmpty_or_nonempty I with hi | hi
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) rate_pos.le
  apply amplify (c := log 3)
  intro m
  have he := (h.power (Fin m)).card_le_three
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul] at he
  have hh := log_le_log (by positivity) he
  rw [log_pow, log_mul (by norm_num) (by positivity), log_exp, mul_assoc] at hh
  exact hh

theorem card_bound (h : Tricolor x y z) :
    (Fintype.card I : ℝ) ≤ exp (Fintype.card ρ * rate) := by
  rcases isEmpty_or_nonempty I with hi | hi
  · simp [(exp_pos _).le]
  exact (log_le_iff_le_exp (by positivity)).mp h.log_bound

theorem exp_three_rate : exp (3 * rate) * 4 = 27 := by
  rw [rate_eq, show 3 * (log 3 - 2 / 3 * log 2) = 3 * log 3 - 2 * log 2 by ring,
      exp_sub, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_natCast_mul,
      exp_log (by norm_num), exp_log (by norm_num)]
  norm_num

theorem cube_iff (n r : ℕ) : n ^ 3 * 4 ^ r ≤ 27 ^ r ↔ (n : ℝ) ≤ exp (r * rate) := by
  have he : exp (r * rate) ^ 3 * 4 ^ r = 27 ^ r := by
    rw [← exp_natCast_mul, Nat.cast_ofNat, mul_left_comm, exp_natCast_mul,
      ← mul_pow, exp_three_rate]
  have hh : n ^ 3 * 4 ^ r ≤ 27 ^ r ↔ (n : ℝ) ^ 3 * 4 ^ r ≤ 27 ^ r := by norm_cast
  rw [hh, ← he, mul_le_mul_iff_left₀ (by positivity)]
  constructor
  · intro h
    exact le_of_not_gt fun ht => h.not_gt (pow_lt_pow_left₀ ht (by positivity) (by decide))
  exact fun h => pow_le_pow_left₀ (Nat.cast_nonneg _) h 3

theorem cube_mono {n m r s : ℕ} (h : n ^ 3 * 4 ^ r ≤ 27 ^ r) (hm : m ≤ n) (hs : r ≤ s) :
    m ^ 3 * 4 ^ s ≤ 27 ^ s := by
  rw [cube_iff] at h ⊢
  exact (Nat.cast_le.mpr hm).trans (h.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) rate_pos.le)))

/-- An integral form, particularly useful for check-count converses. -/
theorem cube_bound (h : Tricolor x y z) :
    Fintype.card I ^ 3 * 4 ^ Fintype.card ρ ≤ 27 ^ Fintype.card ρ := by
  exact (cube_iff _ _).mpr h.card_bound

end F2.Tricolor
