/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.TriangleDensity

/-!
# Sharp counting of binary additive triangles

Theorem 3 of Fox and Lovász (arXiv:1606.01230), specialized
to characteristic two. The finite estimate has no dimension
loss and no hidden multiplicative constants. The proof uses
one extremal sublist, one linear projection, and tensor powers.
-/

open Real Finset

namespace F2.Triangles

private theorem bits {m w : ℕ} (hm : 0 < m) (hw : m ≤ w) :
    ∃ d : ℕ, 168 * w ≤ m * 2 ^ d ∧ m * 2 ^ d ≤ 336 * w := by
  have he : ∃ d : ℕ, 168 * w ≤ m * 2 ^ d :=
    ⟨168 * w, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hm)⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases hd : Nat.find he with
  | zero => rw [pow_zero, mul_one]; omega
  | succ a =>
    have := Nat.find_min he (show a < Nat.find he by omega)
    rw [pow_succ, ← mul_assoc]
    omega

private noncomputable def loss := log 2 + (1 + gap) * log 336

private theorem eliminate {m w d r : ℕ} (hm : 0 < m) (hw : m ≤ w)
    (hb : m * 2 ^ d ≤ 336 * w)
    (he : log w ≤ log 2 + (1 + gap) * (d * log 2) + r * Tricolor.rate) :
    score m w ≤ loss + r * Tricolor.rate := by
  have hp := hm.trans_le hw
  have h₁ := log_le_log (by positivity : 0 < (m : ℝ) * 2 ^ d)
    (show (m : ℝ) * 2 ^ d ≤ 336 * w by exact_mod_cast hb)
  rw [log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity)] at h₁
  unfold score loss
  have := gap_pos
  linarith only [he, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1 + gap)]

variable {I ρ : Type*} [Fintype ρ] {x y z : I → ρ → F2}

private theorem small_cut [DecidableEq I] (h : Triangles x y z)
    {S : Finset I} (hs : S.Nonempty) {d : ℕ} (hd : d ≤ Fintype.card ρ)
    (hi : ∀ i ∈ S, 6 * #(touch (edges x y z S) i) ≤ 2 ^ d) :
    log #(edges x y z S) ≤ log 2 + (1 + gap) * (d * log 2) + Fintype.card ρ * Tricolor.rate := by
  have hp := (card_pos.mpr hs).trans_le (h.card_le _)
  have hh := log_le_log (by positivity) (h.cut hd hi)
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by norm_num) (by positivity),
    log_pow, log_pow, Nat.cast_ofNat, Nat.cast_sub hd] at hh
  linarith only [hh, congrArg (fun a => (d : ℝ) * a) gap_log]

private theorem large_cut (h : Triangles x y z) {S : Finset I} (hs : S.Nonempty)
    {d : ℕ} (hd : Fintype.card ρ ≤ d) :
    log #(edges x y z S) ≤ log 2 + (1 + gap) * (d * log 2) + Fintype.card ρ * Tricolor.rate := by
  have hp := (card_pos.mpr hs).trans_le (h.card_le _)
  have hu : #S ≤ 2 ^ Fintype.card ρ := by
    classical
    simpa [F2, ZMod.card] using Fintype.card_le_of_injective (fun i : S => x i)
      (h.left.comp Subtype.val_injective)
  have hl := log_le_log (by positivity)
    (Nat.cast_le (α := ℝ) |>.mpr ((h.card_upper S).trans (Nat.pow_le_pow_left hu 2)))
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow, log_pow, Nat.cast_ofNat] at hl
  have hg := gap_pos
  have ht : 0 < log 2 := log_pos (by norm_num)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd) ht.le)
    (by positivity : 0 ≤ 1 + gap)
  linarith only [hl, ht, hh, congrArg (fun a => (Fintype.card ρ : ℝ) * a) gap_log]

variable [Fintype I]

private theorem rough [Nonempty I] (h : Triangles x y z) :
    score (Fintype.card I) (count x y z) ≤ loss + Fintype.card ρ * Tricolor.rate := by
  classical
  obtain ⟨S, hs, he, hi⟩ := h.sublist
  have hp := card_pos.mpr hs
  obtain ⟨d, ha, hb⟩ := bits hp (h.card_le S)
  refine he.trans (eliminate hp (h.card_le S) hb ?_)
  rcases le_total (Fintype.card ρ) d with hd | hd
  · exact h.large_cut hs hd
  apply h.small_cut hs hd
  intro i hm
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  exact le_trans (Nat.mul_le_mul_left 6 (hi _ hm)) (by omega)

/-- Fox–Lovász, Theorem 3, binary case in logarithms.
If there are `m` disjoint triangles in `r` bits, then the
total number `w` satisfies `(1+c₂) log m ≤ r A + c₂ log w`,
where `A = H(1/3)` in natural units. -/
theorem log_bound [Nonempty I] (h : Triangles x y z) :
    (1 + gap) * log (Fintype.card I) ≤
      Fintype.card ρ * Tricolor.rate + gap * log (count x y z) := by
  rw [← sub_le_iff_le_add]
  apply Tricolor.amplify (c := loss)
  intro t
  have hh := (h.power (Fin t)).rough
  rw [score, Fintype.card_fun, count_power, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, log_pow, log_pow] at hh
  linarith only [hh]

/-- The binary removal exponent `C₂`. -/
noncomputable def exponent := 1 + 1 / gap

theorem exponent_pos : 0 < exponent := by
  have := gap_pos
  unfold exponent
  positivity

theorem exponent_bounds : 13 < exponent ∧ exponent < 14 := by
  unfold exponent
  have h₁ := (lt_div_iff₀ gap_pos).mpr (show 12 * gap < 1 by linarith [gap_upper])
  have h₂ := (div_lt_iff₀ gap_pos).mpr (show 1 < 13 * gap by linarith [gap_lower])
  constructor <;> linarith

/-- Fox–Lovász, Theorem 3, binary case. For `N = 2^r`,
`m` disjoint triangles force at least `(m/N)^C₂ N²`
additive triples, counting each solution once. -/
theorem counting (h : Triangles x y z) :
    ((Fintype.card I : ℝ) / 2 ^ Fintype.card ρ) ^ exponent *
      ((2 : ℝ) ^ Fintype.card ρ) ^ 2 ≤ count x y z := by
  rcases isEmpty_or_nonempty I with hi | hi
  · simp [zero_rpow exponent_pos.ne']
  have hw : 0 < count x y z := (card_pos.mpr univ_nonempty).trans_le (h.card_le _)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_div (by positivity) (by positivity), log_pow, log_pow, log_pow, Nat.cast_ofNat]
  have he : gap * exponent = 1 + gap := by
    rw [exponent, mul_add, mul_one, mul_div_cancel₀ _ gap_pos.ne', add_comm]
  apply le_of_mul_le_mul_left _ gap_pos
  rw [mul_add, ← mul_assoc, he]
  linarith only [h.log_bound, congrArg (fun a => (Fintype.card ρ : ℝ) * a) gap_log]

/-- Any rational upper estimate `(a+b)/b ≥ C₂` gives a
certificate with natural-number powers only. -/
theorem power_bound [Nonempty I] (h : Triangles x y z) {a b : ℕ}
    (hab : (b : ℝ) ≤ a * gap) (ha : b ≤ a) :
    Fintype.card I ^ (a + b) ≤ (2 ^ Fintype.card ρ) ^ (a - b) * count x y z ^ b := by
  classical
  have hw : 0 < count x y z := (card_pos.mpr univ_nonempty).trans_le (h.card_le _)
  have hp := Fintype.card_pos (α := I)
  have hu : Fintype.card I ≤ 2 ^ Fintype.card ρ := by
    simpa [F2, ZMod.card] using Fintype.card_le_of_injective x h.left
  have hh := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hu)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hh
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    Nat.cast_add, Nat.cast_sub ha]
  apply le_of_mul_le_mul_left _ gap_pos
  have h₁ := mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hh)
  have h₂ := mul_le_mul_of_nonneg_left h.log_bound (Nat.cast_nonneg (α := ℝ) b)
  have h₃ := congrArg (fun v => (b : ℝ) * Fintype.card ρ * v) gap_log
  linarith only [h₁, h₂, h₃]

/-- Integer-only variant with exponent `53/4 = 13.25`,
within `0.011` of the sharp removal exponent. -/
theorem integer_bound [Nonempty I] (h : Triangles x y z) :
    Fintype.card I ^ 53 ≤ (2 ^ Fintype.card ρ) ^ 45 * count x y z ^ 4 := by
  refine h.power_bound (a := 49) (b := 4) ?_ (by decide)
  have hh : 4 / 49 < gap := by
    rw [gap, lt_sub_comm, div_lt_iff₀ (by linarith [log_two_gt_d9]), Tricolor.rate_eq]
    linarith [log_two_gt_d9, log_three_lt_d9]
  push_cast
  linarith

end F2.Triangles
