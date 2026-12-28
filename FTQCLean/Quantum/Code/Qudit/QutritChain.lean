/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritBands
import FTQCLean.Quantum.Code.Qudit.QutritIncrement

/-!
# Propagating the qutrit comparison

New estimate for Zhang–Chen (arXiv:2606.22538v2, eq. (8)). The first
shell has `V B₁ ≤ L₁²/2`; at the second shell we allow `5/9` in place
of `1/2`. All subsequent steps in the inner range preserve this factor.
The ratio test for the current step also controls the preceding shell.
-/

open QuditCrude QuditChain QuditLloyd

namespace QuditBridge

variable {t n s : ℕ} {b : ℚ}

theorem RatioTest.square (h : RatioTest t n s b) (hb : 0 < b) (hb' : b ≤ 1)
    (hs : 1 ≤ s) (hn : s + 1 ≤ n) :
    b ^ 2 * (Lq t n s : ℚ) ^ 2 ≤ (Lq t n (s + 1) : ℚ) ^ 2 := by
  obtain ⟨hl,hr⟩ := h.bounds hb hb' hs hn
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hb.le hl) hr _

namespace Middle

theorem start (h : Middle t n) :
    (Lq t n 0 : ℚ) * Bq 8 t n 1 ≤ 1 / 2 * (Lq t n 1 : ℚ) ^ 2 := by
  have ht : 1 ≤ t := by have := h.radius; omega
  have hn : 1 ≤ n := by have := h.four; omega
  have hn' : 72 * (t : ℚ) ≤ 17 * n := by
    exact_mod_cast (by have := h.lower; omega : 72 * t ≤ 17 * n)
  have hp : 0 ≤ (n : ℚ) - 72 / 17 * t := by linarith
  have hvol : (Lq t n 0 : ℚ) = vol 8 t n := by
    rw [Lq_zero,vol]
    push_cast
    rfl
  rw [hvol,Lq,lloyd_one _ _ _ hn]
  push_cast
  apply vol_mul_Bq_one_le 8 t n (by norm_num) ht h.four
  push_cast
  linarith only [sq_nonneg ((n : ℚ) - 72 / 17 * t),sq_nonneg (t : ℚ),
    mul_nonneg hp (Nat.cast_nonneg t)]

theorem initial_square (h : Middle t n) :
    (Lq t n 0 : ℚ) * Cq t n 0 ≤ 2 * (Lq t n 1 : ℚ) ^ 2 := by
  have hn : 1 ≤ n := by have := h.four; omega
  have hv : Cq t n 0 = Lq t n 0 := by rw [Cq_zero,Lq_zero]
  have hs : (Cq t n 0 : ℚ) - Cq t n 1 = Lq t n 1 := by
    rw [Lq,lloyd_one _ _ _ hn]
    exact_mod_cast (show Cq t n 0 - Cq t n 1 = (8 : ℤ) ^ t * (n - 1).choose t by
      rw [Cq_sub_zero _ _ hn,mul_comm])
  have hb : (Cq t n 1 : ℚ) ≤ Bq 8 t n 1 := by exact_mod_cast (Cq_bounds t hn).2
  have hp : 0 ≤ (Lq t n 0 : ℚ) := by exact_mod_cast (Lq_zero_pos t n).le
  rw [hv] at hs ⊢
  linarith only [h.start,mul_le_mul_of_nonneg_left hb hp,congrArg ((Lq t n 0 : ℚ) * ·) hs,
    sq_nonneg ((Lq t n 0 : ℚ) - Lq t n 1)]

private theorem second (h : Middle t n) :
    (Lq t n 0 : ℚ) * Bq 8 t n 2 ≤ 5 / 9 * (Lq t n 2 : ℚ) ^ 2 := by
  obtain ⟨hr,hb⟩ := h.first
  have hn := h.four
  have hp : 0 ≤ (Lq t n 0 : ℚ) := by exact_mod_cast (Lq_zero_pos t n).le
  have hs := hr.square (by norm_num) (by norm_num) le_rfl (by have := h.radius; omega)
  linarith only [h.start,mul_le_mul_of_nonneg_left hb hp,hs,sq_nonneg (Lq t n 1 : ℚ)]

/-- The inner-shell comparison, uniform in the radius and length. -/
theorem chain (h : Middle t n) (hs : 2 ≤ s) (hs' : 200 * s ≤ 371 * t + 400) :
    (Lq t n 0 : ℚ) * Bq 8 t n s ≤ 5 / 9 * (Lq t n s : ℚ) ^ 2 := by
  induction s,hs using Nat.le_induction with
  | base => exact h.second
  | succ s hs ih =>
    have hs0 : 200 * s ≤ 371 * t + 400 := by omega
    obtain ⟨b,hb,hb',-,hr,hstep⟩ := h.matched hs hs0
    have hn := h.four
    have hp : 0 ≤ (Lq t n 0 : ℚ) := by exact_mod_cast (Lq_zero_pos t n).le
    have hl := hr.square (by linarith) hb' (by omega) (by omega)
    linarith only [mul_le_mul_of_nonneg_left hstep hp,
      mul_le_mul_of_nonneg_left (ih hs0) (sq_nonneg b),hl]

/-- The bound on the previous shell uses the *same* ratio as the
forward step. This avoids a second independent interval parameter. -/
theorem previous (h : Middle t n) (hs : 2 ≤ s) (hs' : 200 * s ≤ 371 * t + 400)
    (hr : RatioTest t n s b) (hb : 0 < b) (hb' : b ≤ 1) :
    (Lq t n 0 : ℚ) * Cq t n (s - 1) ≤ 5 / 9 * (1 / b ^ 2) * (Lq t n s : ℚ) ^ 2 := by
  have hn := h.four
  have hp : 0 ≤ (Lq t n 0 : ℚ) := by exact_mod_cast (Lq_zero_pos t n).le
  have hc : (Cq t n (s - 1) : ℚ) ≤ Bq 8 t n (s - 1) := by
    exact_mod_cast (Cq_bounds t (by omega : s - 1 ≤ n)).2
  have he : (Lq t n 0 : ℚ) * Bq 8 t n (s - 1) ≤ 5 / 9 * (Lq t n (s - 1) : ℚ) ^ 2 := by
    by_cases hs2 : s = 2
    · rw [hs2,show 2 - 1 = (1 : ℕ) by rfl]
      linarith only [h.start,sq_nonneg (Lq t n 1 : ℚ)]
    · exact h.chain (by omega) (by omega)
  have ht := h.radius
  have hl := (hr.of_le hb.le hb' (Nat.sub_le s 1)).square hb hb' (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hl
  refine (mul_le_mul_of_nonneg_left hc hp).trans (he.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  linarith only [hl]

end Middle
end QuditBridge
