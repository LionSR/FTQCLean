/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritRegion

/-!
# A common Lloyd ratio through any specified shell

New estimate for the middle range in Zhang–Chen (arXiv:2606.22538v2,
eq. (8)). Instead of propagating coefficient estimates in the polynomial
degree, use the dual recurrence directly in the shell index. A single
quadratic inequality at the last shell suffices for all preceding steps.
-/

open QuditLloyd

namespace QuditBridge

variable {t n s : ℕ} {r : ℚ}

/-- Quadratic test on a proposed lower bound for the next Lloyd ratio. -/
def RatioTest (t n s : ℕ) (r : ℚ) : Prop :=
  9 * t * r ≤ (1 - r) * (8 * (n - (s : ℚ)) * r - (s - 1))

private theorem Lq_eq_kraw (t n s : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) :
    Lq t n s = krawtchouk 8 (n - 1) t (s - 1) := by
  rw [Lq,lloyd_eq_kpc 8 t n s hs hn,kpc_eq_krawtchouk,
    show n - s + (s - 1) = n - 1 by omega]

theorem Lq_recurrence (t n s : ℕ) (hs : 1 ≤ s) (hn : s + 1 ≤ n) :
    8 * (n - (s : ℚ)) * Lq t n (s + 1) =
      (8 * (n - (s : ℚ)) + (s - 1) - 9 * t) * Lq t n s - (s - 1 : ℚ) * Lq t n (s - 1) := by
  have h := krawtchouk_dual 8 (n - 1) t (s - 1) (by omega)
  have hprev : ((s - 1 : ℕ) : ℤ) * krawtchouk 8 (n - 1) t (s - 1 - 1) =
      ((s - 1 : ℕ) : ℤ) * Lq t n (s - 1) := by
    by_cases h1 : s = 1
    · simp [h1]
    · rw [Lq_eq_kraw t n (s - 1) (by omega) (by omega)]
  rw [hprev,← Lq_eq_kraw t n s hs (by omega),Nat.sub_add_cancel hs,
    ← show Lq t n (s + 1) = krawtchouk 8 (n - 1) t s by
      simpa using Lq_eq_kraw t n (s + 1) (by omega) hn] at h
  have h' := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub hs] at h'
  linarith only [h']

theorem RatioTest.of_le {u : ℕ} (h : RatioTest t n s r) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hu : u ≤ s) : RatioTest t n u r := by
  have hu' : (u : ℚ) ≤ s := by exact_mod_cast hu
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hr1))
  linarith only [hu',mul_le_mul_of_nonneg_right hu' hr]

private theorem RatioTest.step (h : RatioTest t n s r) (hr : 0 < r) (hs : 1 ≤ s)
    (hn : s + 1 ≤ n) (hl : 0 ≤ (Lq t n s : ℚ))
    (hprev : 0 ≤ (s - 1 : ℚ) * ((Lq t n s : ℚ) - r * Lq t n (s - 1))) :
    r * Lq t n s ≤ (Lq t n (s + 1) : ℚ) := by
  have hn' : (s : ℚ) < n := by exact_mod_cast (show s < n by omega)
  have hpos : 0 < 8 * (n - (s : ℚ)) * r := by
    have : 0 < n - (s : ℚ) := sub_pos.mpr hn'
    positivity
  rw [← mul_le_mul_iff_right₀ hpos]
  unfold RatioTest at h
  linarith only [mul_le_mul_of_nonneg_right h hl, hprev,
    congrArg (r * ·) (Lq_recurrence t n s hs hn)]

/-- **Lloyd ratio bound.** A fixed `r` passing the test for `s` also
works for the step immediately preceding it. -/
theorem RatioTest.bounds (h : RatioTest t n s r) (hr : 0 < r) (hr1 : r ≤ 1)
    (hs : 1 ≤ s) (hn : s + 1 ≤ n) :
    0 ≤ (Lq t n s : ℚ) ∧ r * Lq t n s ≤ (Lq t n (s + 1) : ℚ) := by
  induction s,hs using Nat.le_induction with
  | base =>
    have hl : 0 ≤ (Lq t n 1 : ℚ) := by
      rw [Lq,lloyd_one _ _ _ (by omega)]
      positivity
    exact ⟨hl,h.step hr le_rfl hn hl (by simp)⟩
  | succ s hs ih =>
    obtain ⟨hl,he⟩ := ih (h.of_le hr.le hr1 (Nat.le_succ _)) (by omega)
    have hu := (mul_nonneg hr.le hl).trans he
    refine ⟨hu,h.step hr (by omega) hn hu ?_⟩
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he)

end QuditBridge
