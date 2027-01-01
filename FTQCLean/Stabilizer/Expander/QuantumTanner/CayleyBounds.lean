/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Expansion

/-!
# Spectral bounds for the Cayley operators of quantum Tanner codes

The quantum Tanner families of `FTQCLean.FT.ConstantOverhead.QuantumTanner.Overhead` assume
generator sets `A, B` of size `Δ` whose Cayley operators `L_A`, `R_B` (`QuantumTanner.leftOp`,
`QuantumTanner.rightOp`) have norm at most `λ` on the vectors summing to zero. This file proves two
general facts about such bounds.

* **Products.** If the products `a b` (`a ∈ A`, `b ∈ B`) are distinct, then `L_{A B} = L_B ∘ L_A`
  and the bounds multiply (`QuantumTanner.leftOp_mul`, `QuantumTanner.spectral_leftOp_mul`), and
  likewise on the right. A family with `λ ≤ θ Δ` for one `θ < 1` thus gives `λ ≤ θ^k Δ^k` with
  degree `Δ^k`, if the `k`-fold products are distinct.
* **A lower bound.** Every bound satisfies `Δ (|G| - Δ) ≤ λ² (|G| - 1)`
  (`QuantumTanner.card_mul_le_sq_of_spectral`). The test vector is the point mass at `1` minus
  its mean. So `λ ≥ √Δ · √((|G| - Δ) / (|G| - 1))`, and the hypothesis `λ ≤ 2 √Δ` of the quantum
  Tanner families is within a factor of about `2` of what any group allows.
-/

open Finset
open scoped Pointwise

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem sum_leftOp_eq_zero {A : Finset G} {w : G → ℝ} (hw : ∑ g, w g = 0) :
    ∑ g, leftOp A w g = 0 := by
  unfold leftOp
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => by rw [sum_mul_left, hw]

/-! ### Products of generator sets -/

omit [Fintype G] in
/-- **The left operator of a product set** with distinct products: `L_{A B} = L_B ∘ L_A`. -/
theorem leftOp_mul {A B : Finset G}
    (hinj : Set.InjOn (fun p : G × G => p.1 * p.2) (A ×ˢ B : Finset (G × G))) (w : G → ℝ)
    (g : G) : leftOp (A * B) w g = leftOp B (leftOp A w) g := by
  unfold leftOp
  rw [Finset.sum_coe_sort (A * B) (fun c => w (c * g)), Finset.mul_def, Finset.sum_image hinj,
    Finset.sum_product, Finset.sum_coe_sort B (fun b => ∑ a : A, w (a * (b * g)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_coe_sort A (fun a => w (a * (b * g)))]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc]

omit [Fintype G] in
/-- **The right operator of a product set** with distinct products: `R_{B B'} = R_B ∘ R_{B'}`. -/
theorem rightOp_mul {B B' : Finset G}
    (hinj : Set.InjOn (fun p : G × G => p.1 * p.2) (B ×ˢ B' : Finset (G × G))) (v : G → ℝ)
    (g : G) : rightOp (B * B') v g = rightOp B (rightOp B' v) g := by
  unfold rightOp
  rw [Finset.sum_coe_sort (B * B') (fun c => v (g * c)), Finset.mul_def, Finset.sum_image hinj,
    Finset.sum_product, Finset.sum_coe_sort B (fun b => ∑ b' : B', v (g * b * b'))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_coe_sort B' (fun b' => v (g * b * b'))]
  exact Finset.sum_congr rfl fun b' _ => by rw [mul_assoc]

/-- **Spectral bounds multiply under products** of left generator sets with distinct products. -/
theorem spectral_leftOp_mul {A B : Finset G} {lamA lamB : ℝ}
    (hinj : Set.InjOn (fun p : G × G => p.1 * p.2) (A ×ˢ B : Finset (G × G)))
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp B w g ^ 2 ≤ lamB ^ 2 * ∑ g, w g ^ 2)
    (w : G → ℝ) (hw : ∑ g, w g = 0) :
    ∑ g, leftOp (A * B) w g ^ 2 ≤ (lamA * lamB) ^ 2 * ∑ g, w g ^ 2 := by
  simp only [leftOp_mul hinj]
  calc ∑ g, leftOp B (leftOp A w) g ^ 2 ≤ lamB ^ 2 * ∑ g, leftOp A w g ^ 2 :=
        hB _ (sum_leftOp_eq_zero hw)
    _ ≤ lamB ^ 2 * (lamA ^ 2 * ∑ g, w g ^ 2) :=
        mul_le_mul_of_nonneg_left (hA w hw) (sq_nonneg _)
    _ = (lamA * lamB) ^ 2 * ∑ g, w g ^ 2 := by ring

/-- **Spectral bounds multiply under products** of right generator sets with distinct products. -/
theorem spectral_rightOp_mul {B B' : Finset G} {lam lam' : ℝ}
    (hinj : Set.InjOn (fun p : G × G => p.1 * p.2) (B ×ˢ B' : Finset (G × G)))
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB' : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B' v g ^ 2 ≤ lam' ^ 2 * ∑ g, v g ^ 2)
    (v : G → ℝ) (hv : ∑ g, v g = 0) :
    ∑ g, rightOp (B * B') v g ^ 2 ≤ (lam * lam') ^ 2 * ∑ g, v g ^ 2 := by
  simp only [rightOp_mul hinj]
  calc ∑ g, rightOp B (rightOp B' v) g ^ 2 ≤ lam ^ 2 * ∑ g, rightOp B' v g ^ 2 :=
        hB _ (sum_rightOp_eq_zero hv)
    _ ≤ lam ^ 2 * (lam' ^ 2 * ∑ g, v g ^ 2) :=
        mul_le_mul_of_nonneg_left (hB' v hv) (sq_nonneg _)
    _ = (lam * lam') ^ 2 * ∑ g, v g ^ 2 := by ring

/-! ### The trivial lower bound -/

omit [Group G] [DecidableEq G] in
/-- `∑ (u - c)² = m - 2 c m + |G| c²` for a `0/1`-valued `u` with `∑ u = m`. -/
theorem sum_sub_sq_of_idem {u : G → ℝ} (hu : ∀ g, u g ^ 2 = u g) (c : ℝ) :
    ∑ g, (u g - c) ^ 2 = ∑ g, u g - 2 * c * ∑ g, u g + (Fintype.card G : ℝ) * c ^ 2 := by
  have e : ∀ g, (u g - c) ^ 2 = u g - 2 * c * u g + c ^ 2 := fun g => by
    rw [sub_sq, hu]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq G] in
/-- **The trivial lower bound on the expansion of a Cayley graph**: if `L_A` has norm at most `λ`
on the vectors summing to zero, then `|A| (|G| - |A|) ≤ λ² (|G| - 1)`. -/
theorem card_mul_le_sq_of_spectral {A : Finset G} {lam : ℝ}
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lam ^ 2 * ∑ g, w g ^ 2) :
    (A.card : ℝ) * ((Fintype.card G : ℝ) - A.card) ≤ lam ^ 2 * ((Fintype.card G : ℝ) - 1) := by
  classical
  set n : ℝ := (Fintype.card G : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 (Fintype.card_pos (α := G))
  set δ : G → ℝ := fun g => if g = 1 then 1 else 0
  set ι : G → ℝ := fun h => if h⁻¹ ∈ A then 1 else 0
  have hδ2 : ∀ g, δ g ^ 2 = δ g := fun g => by simp only [δ]; split_ifs <;> norm_num
  have hι2 : ∀ g, ι g ^ 2 = ι g := fun g => by simp only [ι]; split_ifs <;> norm_num
  have hδs : ∑ g, δ g = 1 := by simp [δ]
  have hιs : ∑ h, ι h = A.card := by
    simp only [ι, Finset.sum_boole]
    congr 1
    rw [← Finset.card_map (Equiv.toEmbedding (Equiv.inv G))]
    congr 1
    ext x
    simp
  set w : G → ℝ := fun g => δ g - 1 / n
  have hw : ∑ g, w g = 0 := by
    simp only [w, Finset.sum_sub_distrib, hδs, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
    ring
  have hL : ∀ h, leftOp A w h = ι h - A.card / n := by
    intro h
    simp only [leftOp, w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    congr 1
    · simp only [δ, ι, Finset.sum_boole]
      by_cases hh : h⁻¹ ∈ A
      · simp only [hh, ite_true]
        rw [Nat.cast_eq_one, Finset.card_eq_one]
        refine ⟨⟨h⁻¹, hh⟩, ?_⟩
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ha; exact Subtype.ext (eq_inv_of_mul_eq_one_left ha)
        · rintro rfl; simp
      · simp only [hh, ite_false, Nat.cast_eq_zero, Finset.card_eq_zero]
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro ha
        exact hh (by rw [← eq_inv_of_mul_eq_one_left ha]; exact a.property)
    · ring
  have h := hA w hw
  simp only [hL] at h
  rw [sum_sub_sq_of_idem hι2, hιs] at h
  have hw2 : ∑ g, w g ^ 2 = 1 - 1 / n := by
    simp only [w]
    rw [sum_sub_sq_of_idem hδ2, hδs]
    field_simp
    ring
  rw [hw2] at h
  have key : (A.card : ℝ) * (n - A.card) = n * ((A.card : ℝ) - 2 * (A.card / n) * A.card +
      n * (A.card / n) ^ 2) := by
    field_simp
    ring
  have key2 : lam ^ 2 * (n - 1) = n * (lam ^ 2 * (1 - 1 / n)) := by
    field_simp
  rw [key, key2]
  exact mul_le_mul_of_nonneg_left h hn.le

end QuantumTanner
