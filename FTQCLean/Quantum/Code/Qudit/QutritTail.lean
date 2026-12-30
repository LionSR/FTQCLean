/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritRegion

/-!
# A uniform outer-shell estimate for the qutrit Hamming bound

New proof of the outer-shell sign condition for the filter in
Zhang–Chen (arXiv:2606.22538v2, eq. (9)). The split is shifted by
two sites. This makes each relevant ratio of consecutive increments
at least 19. The last two shells are covered by the same argument.
-/

namespace QuditBridge.Middle

variable {t n s : ℕ}

private theorem ell_bound (t k : ℕ) (hlo : 371 * t + 200 ≤ 200 * k) (hhi : k ≤ 2 * t) :
    19 ≤ ell t k := by
  have ha : 371 * (t : ℚ) + 200 ≤ 200 * k := by exact_mod_cast hlo
  have hb : (k : ℚ) ≤ 2 * t := by exact_mod_cast hhi
  have hk : 0 < (k : ℚ) := by linarith
  have ht : 0 ≤ (t : ℚ) := by positivity
  rw [ell,le_div_iff₀ (mul_pos hk (by linarith : (0 : ℚ) < 2 * t - k + 1))]
  have h1 : (0 : ℚ) ≤ 200 * k - 371 * t := by linarith
  have h2 : (0 : ℚ) ≤ 1400 * k - 754 * t := by linarith
  linarith only [mul_nonneg h1 h2,mul_le_mul_of_nonneg_right ha hk.le,
    sq_nonneg (t : ℚ)]

private theorem tail_coefficients (h : Middle t n) (hlo : 371 * t + 400 ≤ 200 * s)
    (hhi : s ≤ 2 * t) :
    let W := 9 * (s : ℚ) * (s - 1)
    0 ≤ W ∧ W ≤ qa t n s (-1) ∧ qa t n s (-1) ≤ 10 * W ∧
    qa t n s 0 ≤ 160 * W ∧ qa t n s 1 ≤ 110 * W := by
  have hn : 5 * (n : ℚ) ≤ 12 * s := by
    exact_mod_cast (by have := h.upper; omega : 5 * n ≤ 12 * s)
  have ht : 50 * (t : ℚ) ≤ 27 * s := by exact_mod_cast (by omega : 50 * t ≤ 27 * s)
  have hs : (74 : ℚ) ≤ s := by exact_mod_cast (by have := h.radius; omega : 74 ≤ s)
  have hsn : 2 * (s : ℚ) + 1 ≤ n := by
    exact_mod_cast (by have := h.four; omega : 2 * s + 1 ≤ n)
  have hS : 0 ≤ (s : ℚ) := by positivity
  dsimp only
  rw [qa_m1,qa_0,qa_p1]
  refine ⟨mul_nonneg (by positivity) (by linarith),?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [mul_left_comm (10 : ℚ) (9 * s)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hnn : (n : ℚ) * n ≤ (12 / 5 * s : ℚ) * (12 / 5 * s) := by
      have : (n : ℚ) ≤ 12 / 5 * s := by linarith
      gcongr
    have hnt : (n : ℚ) * t ≤ (12 / 5 * s : ℚ) * (27 / 50 * s) := by
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith only [hnn,hnt,mul_le_mul_of_nonneg_right hn hS,mul_le_mul_of_nonneg_right ht hS,
      mul_le_mul_of_nonneg_right hs hS, hsn,hs,sq_nonneg (s : ℚ)]
  · have hp : ((n : ℚ) - s) * (8 * n - 14 * s + 7 * t - 8 : ℚ) ≤
        (7 / 5 * s : ℚ) * (9 * s) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    linarith only [hp,mul_le_mul_of_nonneg_right hs hS,sq_nonneg (s : ℚ)]

private theorem tail_sum {W A B C D x y z g : ℚ}
    (hw : 0 ≤ W) (ha : A ≤ 9 * W) (hb : B ≤ 169 * W) (hc : C ≤ 279 * W)
    (hd : 0 ≤ D) (hd' : D ≤ C) (hx : 19 ≤ x) (hy : 19 ≤ y)
    (hz : 19 ≤ z ∨ z = 0) (hg : g ≤ 1 / 18) :
    A + B / y + (C + D * g) / (y * z) ≤ W * x := by
  have h1 : B / y ≤ 169 * W / 19 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hb,mul_le_mul_of_nonneg_left hy hw]
  have h2 : (C + D * g) / (y * z) ≤ 279 * W / (18 * 19) := by
    rcases hz with hz | rfl
    · rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have hm : (19 : ℚ) * 19 ≤ y * z := by gcongr
      linarith only [mul_le_mul_of_nonneg_left hg hd,hd',hc,mul_le_mul_of_nonneg_left hm hw]
    · rw [mul_zero,div_zero]; positivity
  linarith only [ha,h1,h2,hw,mul_le_mul_of_nonneg_left hx hw]

/-- No pointwise test in the radius or the length is needed in the tail. -/
theorem tailOK (h : Middle t n) (hlo : 371 * t + 400 ≤ 200 * s) (hhi : s ≤ 2 * t) :
    TailOK t n s := by
  obtain ⟨hw,hm,hu,hz,hp⟩ := h.tail_coefficients hlo hhi
  let W := 9 * (s : ℚ) * (s - 1)
  have hm2 : qa t n s (-2) = -W := by unfold W; rw [qa_m2]; ring
  have ha : 19 ≤ ell t (s - 1) := ell_bound _ _ (by omega) (by omega)
  have hb : 19 ≤ ell t s := ell_bound _ _ (by omega) hhi
  have hc : 19 ≤ ell t (s + 1) ∨ ell t (s + 1) = 0 := by
    rcases Nat.eq_or_lt_of_le hhi with h' | h'
    · right
      rw [h',ell]
      push_cast
      ring_nf
    · left; exact ell_bound _ _ (by omega) (by omega)
  have hd (he : s + 2 ≤ 2 * t) : 19 ≤ ell t (s + 2) := ell_bound _ _ (by omega) he
  have ht : 0 ≤ qa t n s (-2) + qa t n s (-1) + qa t n s 0 + qa t n s 1 + qa t n s 2 := by
    rw [qa_total]
    have : (1 : ℚ) ≤ n := by exact_mod_cast (by have := h.size; omega : 1 ≤ n)
    exact mul_nonneg (by positivity) (by linarith)
  have hz0 := h.qa_0_nonneg hhi
  have hp0 := h.qa_p1_nonneg hhi
  have hp2 := h.qa_cancel hhi
  rw [hm2] at ht
  unfold TailOK
  dsimp only
  rw [hm2,neg_neg]
  refine ⟨by linarith,by linarith,by linarith,ht,fun e => by linarith [hd e],
    by linarith,fun e => by linarith [ell_bound t (s + 1) (by omega) e],?_⟩
  apply tail_sum hw (by linarith) (by linarith) (by linarith) ht (by linarith) ha hb hc
  split
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith [hd (by assumption)])
  · norm_num

theorem tail (h : Middle t n) (hlo : 371 * t + 400 ≤ 200 * s) (hhi : s ≤ 2 * t) :
    Lq t n 0 * Qq t n s ≤ 81 * hf t n s * Lq t n s ^ 2 :=
  core_of_tail _ _ _ (by omega) hhi (by have := h.four; omega) (h.tailOK hlo hhi)

end QuditBridge.Middle
