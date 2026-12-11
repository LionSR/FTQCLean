/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Two-distance sets

A set of points in `ℝⁿ` is a **two-distance set** if only two distinct nonzero distances occur
between its points.

**Theorems.**

* `TwoDistance.card_le` (Larman–Rogers–Seidel). A two-distance set in `ℝⁿ` has at most
  `C(n + 1, 2) + 2 n + 2 = (n + 1)(n + 4) / 2` points.
* `TwoDistance.card_le_sphere` (Delsarte–Goethals–Seidel). A two-distance set on the unit sphere
  of `ℝⁿ` has at most `C(n + 1, 2) + n = n (n + 3) / 2` points.

The squared distances `α, β` need not be distinct; the statements also cover one-distance sets.

**Proof** (the polynomial method). For each point `vᵢ` put
`fᵢ(x) = (‖x - vᵢ‖² - α)(‖x - vᵢ‖² - β)`. Then `fᵢ(vⱼ) = 0` for `j ≠ i` and `fᵢ(vᵢ) = α β ≠ 0`,
so the restrictions of the `fᵢ` to the point set are linearly independent
(`TwoDistance.linearIndependent`). Expanding `‖x - vᵢ‖² = ‖x‖² - 2 ⟨x, vᵢ⟩ + ‖vᵢ‖²` shows that
each `fᵢ` is a combination of `‖x‖⁴`, `‖x‖² xₐ`, `xₐ x_b`, `xₐ` and `1` (`TwoDistance.f_mem`).
On the unit sphere `‖x‖² = 1 = ∑ₐ xₐ²`, so `xₐ x_b` and `xₐ` already suffice.

## References

* D. G. Larman, C. A. Rogers and J. J. Seidel, *On two-distance sets in Euclidean space*,
  Bull. London Math. Soc. 9 (1977).
* P. Delsarte, J. M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977).
-/

open Finset Module

namespace TwoDistance

variable {ι : Type*} [Fintype ι] {N : ℕ} (v : Fin N → ι → ℝ)

/-- Squared Euclidean distance. -/
def d (x y : ι → ℝ) : ℝ := ∑ a, (x a - y a) ^ 2

/-- The squared norm, as a function on the point set. -/
def q : Fin N → ℝ := fun j => ∑ a, v j a ^ 2

/-- The coordinate product `xₐ x_b`, as a function on the point set. -/
def P (a b : ι) : Fin N → ℝ := fun j => v j a * v j b

/-- The annihilating polynomial of the point `vᵢ`, as a function on the point set. -/
def f (α β : ℝ) (i : Fin N) : Fin N → ℝ := fun j => (d (v i) (v j) - α) * (d (v i) (v j) - β)

theorem linearIndependent {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdist : ∀ i j, i ≠ j → d (v i) (v j) = α ∨ d (v i) (v j) = β) :
    LinearIndependent ℝ (f v α β) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrFun hc j
  rw [Finset.sum_apply, Finset.sum_eq_single j] at h
  · have hjj : d (v j) (v j) = 0 := by simp [d]
    simp only [Pi.smul_apply, smul_eq_mul, f, hjj, Pi.zero_apply] at h
    have : c j * (α * β) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero hα hβ)
  · intro i _ hij
    simp only [Pi.smul_apply, smul_eq_mul, f]
    rcases hdist i j hij with h | h <;> simp [h]
  · simp

/-- Each `fᵢ` lies in any space of functions on the point set containing `‖x‖⁴`, `‖x‖² xₐ`,
`xₐ x_b`, `xₐ` and `1`. -/
theorem f_mem (α β : ℝ) (i : Fin N) (W : Submodule ℝ (Fin N → ℝ))
    (hq2 : q v * q v ∈ W) (hqx : ∀ a, (fun j => q v j * v j a) ∈ W) (hP : ∀ a b, P v a b ∈ W)
    (hx : ∀ a, (fun j => v j a) ∈ W) (h1 : (fun _ => (1 : ℝ)) ∈ W) : f v α β i ∈ W := by
  set c : ℝ := ∑ a, v i a ^ 2
  set L : Fin N → ℝ := fun j => ∑ a, v i a * v j a
  have hd : ∀ j, d (v i) (v j) = q v j - 2 * L j + c := by
    intro j
    simp only [d, q, L, c, sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [sub_add_eq_add_sub, add_comm (∑ a, v i a ^ 2)]
    ring_nf
  have hq : q v ∈ W := by
    have : q v = ∑ a, P v a a := by
      funext j; simp [q, P, Finset.sum_apply, sq]
    rw [this]; exact sum_mem fun a _ => hP a a
  have hL : L ∈ W := by
    have : L = ∑ a, v i a • fun j => v j a := by
      funext j; simp [L, Finset.sum_apply]
    rw [this]; exact sum_mem fun a _ => W.smul_mem _ (hx a)
  have hqL : q v * L ∈ W := by
    have : q v * L = ∑ a, v i a • fun j => q v j * v j a := by
      funext j; simp [L, Finset.sum_apply, mul_sum]; ring_nf
    rw [this]; exact sum_mem fun a _ => W.smul_mem _ (hqx a)
  have hLL : L * L ∈ W := by
    have : L * L = ∑ a, ∑ b, (v i a * v i b) • P v a b := by
      funext j
      simp only [Pi.mul_apply, L, sum_mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [this]; exact sum_mem fun a _ => sum_mem fun b _ => W.smul_mem _ (hP a b)
  have hf : f v α β i = q v * q v - (4 : ℝ) • (q v * L) + (4 : ℝ) • (L * L)
      + (2 * c - α - β) • q v - (2 * (2 * c - α - β)) • L
      + ((c - α) * (c - β)) • (fun _ => (1 : ℝ)) := by
    funext j
    simp only [f, hd, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf]
  refine W.add_mem (W.sub_mem (W.add_mem (W.add_mem (W.sub_mem hq2 (W.smul_mem _ hqL))
    (W.smul_mem _ hLL)) (W.smul_mem _ hq)) (W.smul_mem _ hL)) (W.smul_mem _ h1)

/-- If linearly independent functions all lie in a submodule spanned by `g : κ → M`, there are at
most `card κ` of them. -/
theorem card_le_of_mem_span {κ : Type*} [Fintype κ] (g : κ → Fin N → ℝ) (F : Fin N → Fin N → ℝ)
    (hF : LinearIndependent ℝ F) (hmem : ∀ i, F i ∈ Submodule.span ℝ (Set.range g)) :
    N ≤ Fintype.card κ := by
  set W := Submodule.span ℝ (Set.range g)
  let F' : Fin N → W := fun i => ⟨F i, hmem i⟩
  have hF' : LinearIndependent ℝ F' := LinearIndependent.of_comp W.subtype hF
  have := hF'.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  exact this.trans (finrank_range_le_card g)

/-- **Larman–Rogers–Seidel bound.** A two-distance set in `ℝⁿ` has at most
`C(n + 1, 2) + 2 n + 2` points. -/
theorem card_le {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdist : ∀ i j, i ≠ j → d (v i) (v j) = α ∨ d (v i) (v j) = β) :
    N ≤ (Fintype.card ι + 1).choose 2 + 2 * Fintype.card ι + 2 := by
  classical
  let g : Unit ⊕ ι ⊕ Sym2 ι ⊕ ι ⊕ Unit → Fin N → ℝ :=
    Sum.elim (fun _ => q v * q v) <| Sum.elim (fun a j => q v j * v j a) <|
      Sum.elim (fun s j => Sym2.lift ⟨fun a b => v j a * v j b, fun _ _ => mul_comm _ _⟩ s) <|
        Sum.elim (fun a j => v j a) fun _ _ => 1
  have hmem : ∀ i, f v α β i ∈ Submodule.span ℝ (Set.range g) := by
    intro i
    refine f_mem v α β i _ ?_ ?_ ?_ ?_ ?_
    · exact Submodule.subset_span ⟨Sum.inl (), rfl⟩
    · exact fun a => Submodule.subset_span ⟨Sum.inr (Sum.inl a), rfl⟩
    · exact fun a b => Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl s(a, b))), rfl⟩
    · exact fun a => Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl a))), rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), rfl⟩
  have := card_le_of_mem_span g _ (linearIndependent v hα hβ hdist) hmem
  simp only [Fintype.card_sum, Fintype.card_unit, Sym2.card] at this
  omega

/-- **Delsarte–Goethals–Seidel bound.** A two-distance set on the unit sphere of `ℝⁿ` has at most
`C(n + 1, 2) + n` points. -/
theorem card_le_sphere {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hunit : ∀ j, ∑ a, v j a ^ 2 = 1)
    (hdist : ∀ i j, i ≠ j → d (v i) (v j) = α ∨ d (v i) (v j) = β) :
    N ≤ (Fintype.card ι + 1).choose 2 + Fintype.card ι := by
  classical
  let g : Sym2 ι ⊕ ι → Fin N → ℝ :=
    Sum.elim (fun s j => Sym2.lift ⟨fun a b => v j a * v j b, fun _ _ => mul_comm _ _⟩ s)
      fun a j => v j a
  have hq1 : q v = fun _ => 1 := funext hunit
  have hP : ∀ a b, P v a b ∈ Submodule.span ℝ (Set.range g) :=
    fun a b => Submodule.subset_span ⟨Sum.inl s(a, b), rfl⟩
  have h1 : (fun _ => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range g) := by
    have : (fun _ => (1 : ℝ)) = ∑ a, P v a a := by
      rw [← hq1]; funext j; simp [q, P, Finset.sum_apply, sq]
    rw [this]; exact sum_mem fun a _ => hP a a
  have hmem : ∀ i, f v α β i ∈ Submodule.span ℝ (Set.range g) := by
    intro i
    refine f_mem v α β i _ ?_ ?_ hP ?_ h1
    · rw [hq1]; convert h1 using 1; funext j; simp
    · intro a
      simp only [hq1, one_mul]
      exact Submodule.subset_span ⟨Sum.inr a, rfl⟩
    · exact fun a => Submodule.subset_span ⟨Sum.inr a, rfl⟩
  have := card_le_of_mem_span g _ (linearIndependent v hα hβ hdist) hmem
  simpa only [Fintype.card_sum, Sym2.card] using this

end TwoDistance
