/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Counting with additive characters

Two facts about the complex additive characters of a finite abelian group `G`.

* `AddChar.descend`: a character trivial on the kernel of a surjective homomorphism `f : G → H`
  is the pullback of a character of `H`.
* `AddChar.abs_card_filter_sub_le`: for a map `L : α → G`, a finite set `B ⊆ α` and a set
  `T ⊆ G`, the number of `y ∈ B` with `L y ∈ T` is `|B| |T| / |G|` up to
  `|G|⁻¹ ∑_{ψ ≠ 1} |∑_{t ∈ T} ψ t| |∑_{y ∈ B} ψ (L y)|`.

These are the counting steps of the circle method for the norm equation (Gottesman,
Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`).
-/

namespace AddChar

open Finset

section Descend

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The character of `H` whose pullback along a surjective `f` is `ψ`, for `ψ` trivial on the
kernel of `f`. -/
noncomputable def descend (f : G →+ H) (hf : Function.Surjective f) (ψ : AddChar G ℂ)
    (hψ : ∀ g, f g = 0 → ψ g = 1) : AddChar H ℂ where
  toFun h := ψ (Function.surjInv hf h)
  map_zero_eq_one' := hψ _ (Function.surjInv_eq hf 0)
  map_add_eq_mul' a b := by
    have key : ∀ x y, f x = f y → ψ x = ψ y := fun x y hxy => by
      rw [← sub_add_cancel x y, map_add_eq_mul, hψ _ (by rw [map_sub, hxy, sub_self]), one_mul]
    rw [← map_add_eq_mul]
    exact key _ _ (by rw [map_add, Function.surjInv_eq hf, Function.surjInv_eq hf,
      Function.surjInv_eq hf])

theorem descend_apply (f : G →+ H) (hf : Function.Surjective f) (ψ : AddChar G ℂ)
    (hψ : ∀ g, f g = 0 → ψ g = 1) (g : G) : descend f hf ψ hψ (f g) = ψ g := by
  change ψ (Function.surjInv hf (f g)) = ψ g
  rw [← sub_add_cancel (Function.surjInv hf (f g)) g, map_add_eq_mul,
    hψ _ (by rw [map_sub, Function.surjInv_eq hf, sub_self]), one_mul]

theorem compAddMonoidHom_descend (f : G →+ H) (hf : Function.Surjective f) (ψ : AddChar G ℂ)
    (hψ : ∀ g, f g = 0 → ψ g = 1) : (descend f hf ψ hψ).compAddMonoidHom f = ψ := by
  ext g
  rw [compAddMonoidHom_apply, descend_apply]

end Descend

section Count

variable {G α : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Fourier counting.** The number of `y ∈ B` with `L y ∈ T` is `|B| |T| / |G|` up to
`|G|⁻¹ ∑_{ψ ≠ 1} |∑_{t ∈ T} ψ t| |∑_{y ∈ B} ψ (L y)|`. -/
theorem abs_card_filter_sub_le (L : α → G) (B : Finset α) (T : Finset G) :
    |((B.filter fun y => L y ∈ T).card : ℝ) - B.card * T.card / Fintype.card G| ≤
      (∑ ψ ∈ univ.filter fun ψ : AddChar G ℂ => ψ ≠ 1,
        ‖∑ t ∈ T, ψ t‖ * ‖∑ y ∈ B, ψ (L y)‖) / Fintype.card G := by
  classical
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hG' : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the count times `|G|` as a sum over all characters
  have hsum : ∑ ψ : AddChar G ℂ, (∑ y ∈ B, ψ (L y)) * ∑ t ∈ T, ψ (-t) =
      ((B.filter fun y => L y ∈ T).card : ℂ) * Fintype.card G := by
    calc _ = ∑ y ∈ B, ∑ t ∈ T, ∑ ψ : AddChar G ℂ, ψ (L y - t) := by
          simp_rw [sum_mul_sum, sub_eq_add_neg, map_add_eq_mul]
          rw [sum_comm]
          exact sum_congr rfl fun y _ => sum_comm
      _ = ∑ y ∈ B, if L y ∈ T then (Fintype.card G : ℂ) else 0 := by
          refine sum_congr rfl fun y _ => ?_
          simp_rw [sum_apply_eq_ite, sub_eq_zero]
          exact sum_ite_eq T (L y) _
      _ = _ := by rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  rw [← add_sum_erase _ _ (mem_univ (1 : AddChar G ℂ))] at hsum
  simp only [one_apply, sum_const, nsmul_eq_mul, mul_one] at hsum
  have hdiff : ((B.filter fun y => L y ∈ T).card : ℂ) - B.card * T.card / Fintype.card G =
      (∑ ψ ∈ univ.erase (1 : AddChar G ℂ), (∑ y ∈ B, ψ (L y)) * ∑ t ∈ T, ψ (-t)) /
        Fintype.card G := by
    field_simp
    linear_combination -hsum
  have hn : ‖((B.filter fun y => L y ∈ T).card : ℂ) - B.card * T.card / Fintype.card G‖ =
      |((B.filter fun y => L y ∈ T).card : ℝ) - B.card * T.card / Fintype.card G| := by
    have e : ((B.filter fun y => L y ∈ T).card : ℂ) - B.card * T.card / Fintype.card G =
        (((B.filter fun y => L y ∈ T).card - B.card * T.card / Fintype.card G : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
  rw [← hn, hdiff, norm_div, Complex.norm_natCast, ← filter_ne']
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) hG.le
  refine sum_congr rfl fun ψ _ => ?_
  rw [norm_mul, mul_comm]
  congr 1
  simp_rw [map_neg_eq_conj, ← map_sum, Complex.norm_conj]

end Count

end AddChar
