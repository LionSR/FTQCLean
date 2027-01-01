/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.HighDegree

/-!
# A strictly larger asymptotic prefactor at check weight seven

Higher column degrees force extra splits. Combining these counts
with the check budget improves the quadratic lower bound by a
multiple of `m(m-2) choose(m-9,t-9)`. This correction is of the
same asymptotic order as the original bound.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

private theorem twice_choose_le (ht : 9 ≤ t) (hm : m + 1 = 2 * t - 1) :
    2 * (m - 9).choose (t - 9) ≤ (m + 1).choose t := by
  have hb : (m - 9).choose (t - 9) = (m - 9).choose (m - t) :=
    Nat.choose_symm_of_eq_add (by omega)
  have h₁ := Nat.choose_le_choose (m - t) (show m - 9 ≤ m by omega)
  have h₂ := Nat.choose_le_choose (m - t) (show m - 9 ≤ m - 1 by omega)
  rw [← hb, Nat.choose_symm (by omega : t ≤ m)] at h₁
  rw [← hb, Nat.choose_symm_of_eq_add (by omega : m - 1 = m - t + (t - 1))] at h₂
  have h₃ := h₂.trans (Nat.choose_le_choose _ (show m - 1 ≤ m by omega))
  have he : (m + 1).choose t = m.choose (t - 1) + m.choose t := by
    have hs := Nat.choose_succ_succ m (t - 1)
    rwa [show (t - 1).succ = t by omega] at hs
  rw [he, two_mul]
  exact Nat.add_le_add h₃ h₁

private theorem total_penalty {h k u v : ℕ} (hm : 2 ≤ m)
    (hh : h ≤ m) (hk : k ≤ m) (hb : m - 2 ≤ h + k)
    (hu : 2 * m ≤ 2 + 2 * k + 3 * v ∧ (h = m ∨ 2 * m ≤ 2 + 2 * k + v))
    (hv : 2 * m ≤ 2 + 2 * h + 3 * u ∧ (k = m ∨ 2 * m ≤ 2 + 2 * h + u)) :
    5 * m * (m - 2) ≤ 3 * (m * (h + k) + (h * v + k * u)) := by
  have he : m - 2 + 2 = m := by omega
  have hl := congrArg (m * ·) he
  rcases hu.2 with e | a
  · subst h
    nlinarith only [hl, Nat.mul_le_mul_left m hu.1]
  rcases hv.2 with e | b
  · subst k
    nlinarith only [hl, Nat.mul_le_mul_left m hv.1]
  have hh' : h + k ≤ 2 * m := by omega
  have hd : 2 * m * (m - 2) ≤ m * (h + k) + (h * v + k * u) := by
    have h₁ := Nat.mul_le_mul_left h a
    have h₂ := Nat.mul_le_mul_left k b
    have h₄ := congrArg ((h + k) * ·) he
    have h₅ : 4 * h * k ≤ (h + k) ^ 2 := by nlinarith [sq_nonneg ((h : ℤ) - k)]
    nlinarith only [h₁, h₂, h₄, h₅,
      Nat.mul_le_mul_left (h + k - (m - 2)) hh',
      congrArg (fun a => a * (h + k)) (Nat.sub_add_cancel hb),
      congrArg (fun a => a * m) (Nat.sub_add_cancel hb)]
  nlinarith only [hd]

private theorem corrected {a b g p : ℕ} (hb : m - 2 ≤ b) (hg : 2 * p ≤ g)
    (ha : 5 * m * (m - 2) ≤ 3 * (m * b + a)) :
    3 * m * (m - 2) * g + 4 * m * (m - 2) * p ≤ 3 * (m * b * g + 2 * a * p) := by
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hg
  rw [hx]
  nlinarith only [Nat.mul_le_mul_right p ha, Nat.mul_le_mul_left (m * x) hb]

/-- **An additional quadratic contribution at weight seven.** With
`d=m+1` and `t=(d+1)/2`, the excess over the previous lower bound
is at least `4/3 · (d-1)(d-3) choose(d-10,t-9)`. -/
theorem seven_excess (h : RepBasis H) (k : RepBasis K) (ht : 9 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 7) (hz : (hgpHZ H K).RowWeightLe 7) :
    ((3 * ((2 * (m + 1) + m * (m - 2)) * (m + 1).choose t) +
       4 * m * (m - 2) * (m - 9).choose (t - 9) : ℕ) : ℝ) ≤
      3 * (hgp H K).toStabCode.leadingRisk t := by
  have hd := StabCode.le_distance_iff.mp (h.distance k).ge
  have hz' := swapped_row_weight hz
  have hb := h.seven k hm hx hz
  have ha := total_penalty (by omega) h.links_le k.links_le hb
    (h.high_other k (by omega) hx) (k.high_other h (by omega) hz')
  have he := corrected hb (twice_choose_le ht hm) ha
  have hu := k.split_excess (w := 3) (k.four_of_seven h (by omega) hz') ht (by omega) hm
  have hv := h.split_excess (w := 3) (h.four_of_seven k (by omega) hx) ht (by omega) hm
  rw [leadingRisk_eq_independentCount hd (by omega) (by omega) (by omega) (by omega),
    independentCount, h.count k (by omega) hm, k.count h (by omega) hm,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Nat.cast_mul, Nat.cast_le]
  rw [show (3 : ℕ) * 3 = 9 by decide] at hu hv
  nlinarith only [he, Nat.mul_le_mul_left (links H).card hu,
    Nat.mul_le_mul_left (links K).card hv]

end HGP.RepBasis
