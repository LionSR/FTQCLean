/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Gerzon's bound on equiangular lines

A family of unit vectors is **equiangular** if all pairwise inner products have the same absolute
value `α < 1`.

**Theorems.**

* **Real** (`Equiangular.card_le_real`, Gerzon). There are at most `n (n + 1) / 2` equiangular
  lines in `ℝⁿ`: the rank-one matrices `vᵢ vᵢᵀ` are linearly independent symmetric matrices.
* **Complex** (`Equiangular.card_le_complex`). There are at most `d²` equiangular lines in `ℂᵈ`:
  the projections `vᵢ vᵢ*` are linearly independent in `M_d(ℂ)`. Equality is the case of a
  symmetric informationally complete POVM (SIC-POVM), with `|⟨vᵢ, vⱼ⟩|² = 1 / (d + 1)`.

**Proof.** If `∑ cᵢ vᵢ vᵢ* = 0`, pairing with `vⱼ vⱼ*` gives `∑ᵢ cᵢ |⟨vᵢ, vⱼ⟩|² = 0`, that is
`(1 - α²) cⱼ + α² ∑ᵢ cᵢ = 0` for every `j`; summing over `j` forces `∑ cᵢ = 0` and then `c = 0`
(`Equiangular.eq_zero_of_gram`).

## References

* P. W. H. Lemmens and J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973).
* J. M. Renes, R. Blume-Kohout, A. J. Scott and C. M. Caves, *Symmetric informationally complete
  quantum measurements*, J. Math. Phys. 45 (2004).
-/

open Finset Module

namespace Equiangular

/-- The Gram matrix `(1 - α) I + α J` is nonsingular when `1 - α ≠ 0` and `1 - α + N α ≠ 0`. -/
theorem eq_zero_of_gram {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ] (c : κ → K) (α : K)
    (h1 : 1 - α ≠ 0) (h2 : 1 - α + Fintype.card κ * α ≠ 0)
    (h : ∀ j, ∑ k, c k * (if k = j then 1 else α) = 0) (j : κ) : c j = 0 := by
  have hj : ∀ j, α * ∑ k, c k + (1 - α) * c j = 0 := by
    intro j
    rw [← h j]
    have : ∀ k, c k * (if k = j then 1 else α) = α * c k + (if k = j then (1 - α) * c k else 0) :=
      fun k => by split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, sum_ite_eq']
    simp
  have hS : ∑ k, c k = 0 := by
    have := sum_congr rfl fun j (_ : j ∈ univ) => hj j
    rw [sum_add_distrib, sum_const, card_univ, ← mul_sum, sum_const_zero, nsmul_eq_mul] at this
    have h3 : (∑ k, c k) * (1 - α + Fintype.card κ * α) = 0 := by linear_combination this
    exact (mul_eq_zero.mp h3).resolve_right h2
  have := hj j
  rw [hS, mul_zero, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left h1

variable {ι : Type*} [Fintype ι]

/-- **Gerzon's bound in `ℝⁿ`.** -/
theorem card_le_real {N : ℕ} (v : Fin N → ι → ℝ) {α : ℝ} (hα : α ^ 2 < 1)
    (hnorm : ∀ i, ∑ a, v i a ^ 2 = 1)
    (hang : ∀ i j, i ≠ j → (∑ a, v i a * v j a) ^ 2 = α ^ 2) :
    N ≤ (Fintype.card ι + 1).choose 2 := by
  set w : Fin N → Sym2 ι → ℝ := fun k =>
    Sym2.lift ⟨fun a b => v k a * v k b, fun a b => mul_comm _ _⟩
  have hw : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hab : ∀ a b, ∑ k, c k * (v k a * v k b) = 0 := by
      intro a b
      have := congrFun hc s(a, b)
      simpa [w, Finset.sum_apply] using this
    refine eq_zero_of_gram c (α ^ 2) (by linarith) ?_ ?_
    · have : (0 : ℝ) ≤ Fintype.card (Fin N) * α ^ 2 := by positivity
      linarith
    · intro j
      have hcontr : ∑ k, c k * (∑ a, v k a * v j a) ^ 2 =
          ∑ a, ∑ b, (∑ k, c k * (v k a * v k b)) * (v j a * v j b) := by
        simp_rw [sq, sum_mul_sum, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring
      have hzero : ∑ k, c k * (∑ a, v k a * v j a) ^ 2 = 0 := by
        rw [hcontr]; simp [hab]
      rw [← hzero]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hkj
      · subst hkj
        rw [sum_congr rfl fun a _ => (sq (v k a)).symm, hnorm, one_pow]
      · rw [hang k j hkj]
  have := hw.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_fintype_fun_eq_card, Sym2.card] at this

/-- **Gerzon's bound in `ℂᵈ`** (the SIC-POVM bound). -/
theorem card_le_complex {N : ℕ} (v : Fin N → ι → ℂ) {α : ℝ} (hα : α < 1) (hα0 : 0 ≤ α)
    (hnorm : ∀ i, ∑ a, ‖v i a‖ ^ 2 = 1)
    (hang : ∀ i j, i ≠ j → ‖∑ a, (starRingEnd ℂ) (v i a) * v j a‖ ^ 2 = α) :
    N ≤ Fintype.card ι ^ 2 := by
  set w : Fin N → ι × ι → ℂ := fun k p => v k p.1 * (starRingEnd ℂ) (v k p.2)
  have hw : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hab : ∀ a b, ∑ k, c k * (v k a * (starRingEnd ℂ) (v k b)) = 0 := by
      intro a b
      have := congrFun hc (a, b)
      simpa [w, Finset.sum_apply] using this
    refine eq_zero_of_gram c (α : ℂ) ?_ ?_ ?_
    · intro h
      have : (1 : ℂ) - α = ((1 - α : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_eq_zero] at h
      linarith
    · intro h
      have : (1 : ℂ) - α + Fintype.card (Fin N) * α =
          ((1 - α + Fintype.card (Fin N) * α : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_eq_zero] at h
      have : (0 : ℝ) ≤ Fintype.card (Fin N) * α := by positivity
      linarith
    · intro j
      -- `|⟨v_k, v_j⟩|² = ⟨v_j, v_k⟩ ⟨v_k, v_j⟩`
      have hip : ∀ k, ((‖∑ a, (starRingEnd ℂ) (v k a) * v j a‖ ^ 2 : ℝ) : ℂ) =
          (∑ a, v k a * (starRingEnd ℂ) (v j a)) * (∑ b, (starRingEnd ℂ) (v k b) * v j b) := by
        intro k
        rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, map_sum]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        simp [mul_comm]
      have hcontr : ∑ k, c k * ((‖∑ a, (starRingEnd ℂ) (v k a) * v j a‖ ^ 2 : ℝ) : ℂ) =
          ∑ a, ∑ b, (∑ k, c k * (v k a * (starRingEnd ℂ) (v k b))) *
            ((starRingEnd ℂ) (v j a) * v j b) := by
        simp_rw [hip, sum_mul_sum, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => by ring
      have hzero : ∑ k, c k * ((‖∑ a, (starRingEnd ℂ) (v k a) * v j a‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [hcontr]; simp [hab]
      rw [← hzero]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with hkj
      · subst hkj
        congr 1
        have : ∑ a, (starRingEnd ℂ) (v k a) * v k a = ((∑ a, ‖v k a‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine sum_congr rfl fun a _ => ?_
          rw [mul_comm, Complex.mul_conj']
        rw [this, hnorm k, Complex.ofReal_one, norm_one, one_pow, Complex.ofReal_one]
      · rw [hang k j hkj]
  have := hw.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_fintype_fun_eq_card, Fintype.card_prod, ← sq] at this

end Equiangular
