/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritChain
import FTQCLean.Quantum.Code.Qudit.QutritEnvelope
import FTQCLean.Quantum.Code.Qudit.QutritTail

/-!
# Closing the middle range of the qutrit filter

New proof of the comparison for Zhang–Chen's filter
(arXiv:2606.22538v2, eq. (9)). We use the forward cancellation in the
inner range and the increment ratio in the outer range. The resulting
`QuditBridge.Middle.core` discharges the shell hypothesis of
`QCode.quditHammingBound_three_of_core` throughout the remaining lengths.
-/

open QuditCrude

namespace QuditBridge.Middle

variable {t n s : ℕ}

private theorem expand (t n s : ℕ) (hs : 1 ≤ s) :
    (Qq t n s : ℚ) = qa t n s (-2) * Cq t n (s - 2) + qa t n s (-1) * Cq t n (s - 1) +
      qa t n s 0 * Cq t n s + qa t n s 1 * Cq t n (s + 1) + qa t n s 2 * Cq t n (s + 2) := by
  by_cases hs' : 2 ≤ s
  · exact Qq_expand t n s hs'
  rw [show s = 1 by omega]
  norm_num [Qq,Top,qa]
  ring

/-- Keep the cancellation between shells `s+1` and `s+2`. Since
`C₁ - C₂ ≤ 2B₁/3` at this pair, `C₁ - 4C₂/5 ≤ 11B₁/15`. -/
private theorem forward (h : Middle t n) (hs : 1 ≤ s) (hs' : s + 1 ≤ 2 * t) :
    qa t n s 1 * Cq t n (s + 1) + qa t n s 2 * Cq t n (s + 2) ≤
      (11 / 15) * qa t n s 1 * Bq 8 t n (s + 1) := by
  have hn := h.four
  have hc : (Cq t n (s + 1) : ℚ) ≤ Bq 8 t n (s + 1) := by
    exact_mod_cast (Cq_bounds t (by omega : s + 1 ≤ n)).2
  have hp : 0 ≤ (Cq t n (s + 2) : ℚ) := by
    exact_mod_cast (Cq_bounds t (by omega : s + 2 ≤ n)).1
  have hd : 3 * ((Cq t n (s + 1) : ℚ) - Cq t n (s + 2)) ≤ 2 * Bq 8 t n (s + 1) := by
    exact_mod_cast h.drop_le (by omega) hs'
  have he : (Cq t n (s + 1) : ℚ) - 4 / 5 * Cq t n (s + 2) ≤ 11 / 15 * Bq 8 t n (s + 1) := by
    linarith only [hc,hd]
  linarith only [mul_le_mul_of_nonneg_left he (h.qa_p1_nonneg (by omega : s ≤ 2 * t)),
    mul_le_mul_of_nonneg_right (h.qa_cancel (by omega : s ≤ 2 * t)) hp]

private theorem filter_upper (h : Middle t n) (hs : 1 ≤ s) (hs' : s + 1 ≤ 2 * t) :
    (Qq t n s : ℚ) ≤ qa t n s (-1) * Cq t n (s - 1) +
      qa t n s 0 * Bq 8 t n s + (11 / 15) * qa t n s 1 * Bq 8 t n (s + 1) := by
  have hn := h.four
  have h1 : (1 : ℚ) ≤ s := by exact_mod_cast hs
  have h2 : qa t n s (-2) ≤ 0 := by rw [qa_m2]; nlinarith
  have hp : 0 ≤ (Cq t n (s - 2) : ℚ) := by
    exact_mod_cast (Cq_bounds t (by omega : s - 2 ≤ n)).1
  have hc : (Cq t n s : ℚ) ≤ Bq 8 t n s := by
    exact_mod_cast (Cq_bounds t (by omega : s ≤ n)).2
  rw [expand t n s hs]
  linarith only [mul_nonpos_of_nonpos_of_nonneg h2 hp,h.forward hs hs',
    mul_le_mul_of_nonneg_left hc (h.qa_0_nonneg (by omega : s ≤ 2 * t))]

private theorem combine (h : Middle t n) (hs : 1 ≤ s) (hs' : s + 1 ≤ 2 * t)
    {a u z : ℚ} (hz : 0 ≤ z)
    (hm : (Lq t n 0 : ℚ) * Cq t n (s - 1) ≤ a * u * (Lq t n s : ℚ) ^ 2)
    (hb : (Lq t n 0 : ℚ) * Bq 8 t n s ≤ a * (Lq t n s : ℚ) ^ 2)
    (hp : (Bq 8 t n (s + 1) : ℚ) ≤ z * Bq 8 t n s)
    (he : a * weighted t n s u z ≤ 81 * hf t n s) :
    Lq t n 0 * Qq t n s ≤ 81 * hf t n s * Lq t n s ^ 2 := by
  have hl : 0 ≤ (Lq t n 0 : ℚ) := by exact_mod_cast (Lq_zero_pos t n).le
  have hs2 : s ≤ 2 * t := by omega
  have hfwd : (Lq t n 0 : ℚ) * Bq 8 t n (s + 1) ≤ z * a * (Lq t n s : ℚ) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hp hl,mul_le_mul_of_nonneg_left hb hz]
  have hh : (Lq t n 0 : ℚ) * Qq t n s ≤ 81 * hf t n s * (Lq t n s : ℚ) ^ 2 := by
    unfold weighted at he
    linarith only [mul_le_mul_of_nonneg_left (h.filter_upper hs hs') hl,
      mul_le_mul_of_nonneg_left hm (h.qa_m1_nonneg hs2),
      mul_le_mul_of_nonneg_left hb (h.qa_0_nonneg hs2),
      mul_le_mul_of_nonneg_left hfwd (h.qa_p1_nonneg hs2),
      mul_le_mul_of_nonneg_right he (sq_nonneg (Lq t n s : ℚ))]
  exact_mod_cast hh

theorem inner (h : Middle t n) (hs : 1 ≤ s) (hs' : 200 * s ≤ 371 * t + 400) :
    Lq t n 0 * Qq t n s ≤ 81 * hf t n s * Lq t n s ^ 2 := by
  have hu : s + 1 ≤ 2 * t := by have := h.radius; omega
  by_cases hs2 : 2 ≤ s
  · obtain ⟨b,hb,hb',hz,hr,hstep⟩ := h.matched hs2 hs'
    have hb0 : 0 < b := by linarith
    have hz' : 9 / 100 ≤ b ^ 2 := by nlinarith
    exact h.combine hs hu (sq_nonneg b) (h.previous hs2 hs' hr hb0 hb') (h.chain hs2 hs')
      hstep (h.envelope hs (by omega) hz' hz)
  · have he : s = 1 := by omega
    subst s
    refine h.combine hs hu (u := 4) (z := 3 / 5) (by norm_num) ?_ h.start ?_ h.envelope_first
    · norm_num
      linarith only [h.initial_square]
    · refine h.first.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      norm_num

/-- **The qutrit bridge inequality in the middle length range.**
The outer and inner proofs overlap at `200s = 371t + 400`. -/
theorem core (h : Middle t n) : BridgeCore t n := by
  intro s hs hs'
  rcases le_total (200 * s) (371 * t + 400) with hi | ho
  · exact h.inner hs hi
  · exact h.tail ho hs'

end QuditBridge.Middle
