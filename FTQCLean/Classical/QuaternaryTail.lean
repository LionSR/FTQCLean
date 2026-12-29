/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Combinatorics.FourthMoment
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# A lower tail of constant mass for four-letter words

Under the uniform measure at least `1/28` of all length-`s` words
have weight at most `(3s - l)/4` if `4l² ≤ s`. A fourth-moment
argument on one bit gives a large bias with constant probability.
Translating a frequent letter to zero converts the bias into the
claimed Hamming bound. No central limit estimate is needed.
-/

open Finset EfronStein KolmogorovMaximal HajekRenyi FourthMoment

namespace QuaternaryTail

abbrev Letter := F2 × F2

variable {s l : ℕ}

/-- Low-weight four-letter words, with a specified integer margin. -/
def pool (s l : ℕ) := univ.filter fun x : Fin s → Letter => 4 * hammingNorm x + l ≤ 3 * s

private noncomputable def coin (_ : Letter) : ℝ := 1 / 4

private def sign (c : Letter) : ℝ := if c.1 = 0 then 1 else -1

private theorem norm : ∑ c, coin c = 1 := by
  norm_num [coin, Fintype.card_prod, ZMod.card]

private theorem centered : ∑ c, coin c * sign c = 0 := by
  norm_num [Fintype.sum_prod_type, F2.sum_eq, coin, sign]

private def bias (x : Fin s → Letter) := ∑ i, sign (x i)

private theorem moments (hs : 0 < s) :
    E coin (fun x : Fin s → Letter => bias x ^ 2) = s ∧
    E coin (fun x : Fin s → Letter => bias x ^ 4) ≤ 4 * (s : ℝ) ^ 2 := by
  let φ := fun _ : Fin s => sign
  have hv (i : Fin s) : v coin φ i = 1 := by
    norm_num [v, φ, Fintype.sum_prod_type, F2.sum_eq, coin, sign]
  have hu (i : Fin s) : μ coin φ i = 1 := by
    norm_num [μ, φ, Fintype.sum_prod_type, F2.sum_eq, coin, sign]
  have hf : univ.filter (fun i : Fin s => i.val < s) = univ := by ext; simp
  have he (x : Fin s → Letter) : S φ s x = bias x := by rw [S, hf]; rfl
  have h₂ := E_sq_S norm φ (fun _ => centered) s le_rfl
  have h₄ := E_pow_four_le (r := coin) (by intro; unfold coin; norm_num)
    norm φ (fun _ => centered) s le_rfl
  simp only [he, hf, hv, hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at h₂ h₄
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  exact ⟨h₂, h₄.trans (by nlinarith)⟩

private theorem estimate (hl : 4 * l ^ 2 ≤ s) (z : ℝ) :
    8 * (s : ℝ) * z ^ 2 ≤ z ^ 4 + (2 * (s : ℝ) ^ 2 +
      14 * (s : ℝ) ^ 2 * (if (l : ℝ) ≤ |z| then 1 else 0)) := by
  split
  · nlinarith [sq_nonneg (z ^ 2 - 4 * s)]
  rename_i h
  have hl' : 4 * (l : ℝ) ^ 2 ≤ s := by exact_mod_cast hl
  have hh : 4 * z ^ 2 ≤ (s : ℝ) := by
    rw [← sq_abs]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge h) 2)
      (by norm_num : (0 : ℝ) ≤ 4)).trans hl'
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg s : (0 : ℝ) ≤ s), sq_nonneg (z ^ 2)]

noncomputable section

private def large (s l : ℕ) := univ.filter fun x : Fin s → Letter => (l : ℝ) ≤ |bias x|

private theorem bias_mass (hs : 0 < s) (hl : 4 * l ^ 2 ≤ s) :
    4 ^ s ≤ 7 * #(large s l) := by
  have h := E_mono (r := coin) (by intro; unfold coin; norm_num)
    (fun x : Fin s → Letter => estimate hl (bias x))
  obtain ⟨h₂, h₄⟩ := moments hs
  rw [E_smul, E_add, E_add, E_const norm, E_smul, h₂] at h
  let p := E coin (fun x : Fin s → Letter => if (l : ℝ) ≤ |bias x| then 1 else 0)
  have hp : 1 ≤ 7 * p := by
    have hs' : 0 < (s : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (s : ℝ) ^ 2)
    unfold p
    linarith
  have he : p = ((4 : ℝ) ^ s)⁻¹ * #(large s l) := by
    unfold p E
    simp only [coin, prod_const, card_univ, Fintype.card_fin, one_div, inv_pow, ← mul_sum]
    rw [large, natCast_card_filter]
  rw [he, mul_left_comm, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul] at hp
  exact_mod_cast hp

private def freq (x : Fin s → Letter) (c : Letter) := #(univ.filter fun i => x i = c)

private theorem freq_total (x : Fin s → Letter) :
    freq x (0, 0) + freq x (0, 1) + (freq x (1, 0) + freq x (1, 1)) = s := by
  have he := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := x)
    (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin, Fintype.sum_prod_type] at he
  simpa only [freq, F2.sum_eq] using he.symm

private theorem freq_bias (x : Fin s → Letter) :
    bias x = (freq x (0, 0) : ℝ) + freq x (0, 1) -
      ((freq x (1, 0) : ℝ) + freq x (1, 1)) := by
  simp only [bias, freq, natCast_card_filter, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨a, b⟩ := x i
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> norm_num [sign]

private theorem frequent {x : Fin s → Letter} (hx : x ∈ large s l) :
    ∃ c, s + l ≤ 4 * freq x c := by
  have ht := freq_total x
  have hb := (mem_filter.mp hx).2
  rw [freq_bias, le_abs] at hb
  by_contra! h
  rcases hb with hb | hb
  · have hh : l + (freq x (1, 0) + freq x (1, 1)) ≤
        freq x (0, 0) + freq x (0, 1) := by
      exact_mod_cast (le_sub_iff_add_le.mp hb)
    have := h (0, 0)
    have := h (0, 1)
    omega
  rw [neg_sub] at hb
  have hh : l + (freq x (0, 0) + freq x (0, 1)) ≤
      freq x (1, 0) + freq x (1, 1) := by
    exact_mod_cast (le_sub_iff_add_le.mp hb)
  have := h (1, 0)
  have := h (1, 1)
  omega

/-- A counting lower bound uniform over the length and the margin. -/
theorem pool_lower (hs : 0 < s) (hl : 4 * l ^ 2 ≤ s) :
    4 ^ s ≤ 28 * #(pool s l) := by
  let shifts := fun c : Letter => (pool s l).image fun x => x + fun _ => c
  have hsub : large s l ⊆ univ.biUnion shifts := by
    intro x hx
    obtain ⟨c, hc⟩ := frequent hx
    let y := x - fun _ => c
    have hcard : hammingNorm y + freq x c = s := by
      simp only [hammingNorm, y, Pi.sub_apply, sub_ne_zero, freq]
      rw [add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_image.mpr
      ⟨y, mem_filter.mpr ⟨mem_univ _, by omega⟩, sub_add_cancel _ _⟩⟩
  have hh : #(large s l) ≤ 4 * #(pool s l) := by
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    refine (sum_le_sum (fun c _ => show #(shifts c) ≤ #(pool s l) from card_image_le)).trans ?_
    simp [Fintype.card_prod, ZMod.card]
  have := bias_mass hs hl
  omega

end
end QuaternaryTail
