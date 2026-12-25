/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.ConstacyclicRoots
import Mathlib.Algebra.Field.GeomSum

/-!
# The twisted Fourier transform and Hermitian orthogonality

Let `α ∈ M` be a primitive `n`-th root of unity and `β ∈ M`. The *twisted transform* of a word
`x : ZMod n → M` is `x̂_k = ∑_j x_j β^j α^{k j}`, the value of its polynomial at `β α^k`
(`ConstacyclicCode.Fourier.transform`). When `β^n = λ` the points `β α^k` are the roots of
`X^n - λ`, so this is the transform adapted to `λ`-constacyclic codes.

**Inversion.** `∑_k x̂_k α^{-i k} = n β^i x_i` (`ConstacyclicCode.Fourier.sum_transform_mul`):
the inner sums `∑_k (α^{j-i})^k` vanish unless `j = i`.

**Orthogonality.** Let `τ` be a ring endomorphism of `M` with `τ α = α^Q`, `τ β = β^Q`, and
suppose `β^{Q+1} = α^s`. Then
`n² ∑_i τ(x_i) x'_i = ∑_{k,l} τ(x̂_k) x̂'_l ∑_i α^{-i (s + Q k + l)}`, so the sum `∑_i τ(x_i) x'_i`
vanishes as soon as `x̂_k = 0` or `x̂'_l = 0` whenever `s + Q k + l ≡ 0 (mod n)`
(`ConstacyclicCode.Fourier.sum_mul_eq_zero`). With `τ` the `q`-power Frobenius this is the
Hermitian inner product, and the criterion is the standard defining-set test for Hermitian
self-orthogonality of constacyclic codes.

## References

* X. Kai and S. Zhu, *New quantum MDS codes from negacyclic codes*, IEEE Trans. Inf. Theory 59
  (2013).
* G. G. La Guardia, *New quantum MDS codes*, IEEE Trans. Inf. Theory 57 (2011).
-/

open Polynomial Finset

namespace ConstacyclicCode.Fourier

variable {M : Type*} [Field M] {n : ℕ} [NeZero n]

theorem sum_val (f : ℕ → M) : ∑ i : ZMod n, f i.val = ∑ i ∈ range n, f i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos n)).symm⟩
  exact Fin.sum_univ_eq_sum_range f (m + 1)

theorem sum_pow_val_eq_zero {γ : M} (hγ : γ ^ n = 1) (h1 : γ ≠ 1) :
    ∑ i : ZMod n, γ ^ i.val = 0 := by
  rw [sum_val (fun i => γ ^ i), geom_sum_eq h1 n, hγ, sub_self, zero_div]

/-- The twisted transform `x̂_k = ∑_j x_j β^j α^{k j}`. -/
def transform (α β : M) (x : ZMod n → M) (k : ZMod n) : M :=
  ∑ j, x j * β ^ j.val * α ^ (k.val * j.val)

variable {α : M}

/-- **Fourier inversion.** `∑_k x̂_k α^{-i k} = n β^i x_i`. -/
theorem sum_transform_mul (hα : IsPrimitiveRoot α n) (β : M) (x : ZMod n → M) (i : ZMod n) :
    ∑ k, transform α β x k * α⁻¹ ^ (i.val * k.val) = n * β ^ i.val * x i := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hinner : ∀ j : ZMod n, ∑ k : ZMod n, (α ^ j.val * α⁻¹ ^ i.val) ^ k.val =
      if j = i then (n : M) else 0 := by
    intro j
    split_ifs with hji
    · subst hji
      simp [mul_inv_cancel₀ (pow_ne_zero _ hα0)]
    · refine sum_pow_val_eq_zero ?_ ?_
      · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j.val, mul_comm i.val, pow_mul, pow_mul,
          hα.pow_eq_one, hα.inv.pow_eq_one, one_pow, one_pow, mul_one]
      · intro h
        apply hji
        have h2 : α ^ j.val = α ^ i.val := by
          rw [← mul_inv_eq_one₀ (pow_ne_zero _ hα0), ← inv_pow]
          exact h
        exact ZMod.val_injective n (hα.pow_inj (ZMod.val_lt j) (ZMod.val_lt i) h2)
  calc ∑ k, transform α β x k * α⁻¹ ^ (i.val * k.val)
      = ∑ j, x j * β ^ j.val * ∑ k : ZMod n, (α ^ j.val * α⁻¹ ^ i.val) ^ k.val := by
        simp only [transform, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring_nf
    _ = n * β ^ i.val * x i := by
        simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

/-- **Orthogonality from the transform.** If `τ α = α^Q`, `τ β = β^Q`, `β^{Q+1} = α^s` and
`x̂_k = 0` or `x̂'_l = 0` whenever `s + Q k + l ≡ 0 (mod n)`, then `∑_i τ(x_i) x'_i = 0`. -/
theorem sum_mul_eq_zero (hα : IsPrimitiveRoot α n) {β : M} (τ : M →+* M) {Q s : ℕ}
    (hτα : τ α = α ^ Q) (hτβ : τ β = β ^ Q) (hs : β ^ (Q + 1) = α ^ s) (x x' : ZMod n → M)
    (hvan : ∀ k l : ZMod n, ((s + Q * k.val + l.val : ℕ) : ZMod n) = 0 →
      transform α β x k = 0 ∨ transform α β x' l = 0) :
    ∑ i, τ (x i) * x' i = 0 := by
  have hα0 : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have := hα.neZero'
  have hN : (n : M) ≠ 0 := NeZero.ne _
  set a := α⁻¹
  have hτa : τ a = a ^ Q := by rw [map_inv₀, hτα, inv_pow]
  -- the identity for each coordinate
  have hcoord : ∀ i : ZMod n, (n : M) ^ 2 * (τ (x i) * x' i) =
      ∑ k, ∑ l, τ (transform α β x k) * transform α β x' l *
        a ^ (i.val * (s + Q * k.val + l.val)) := by
    intro i
    have h1 := sum_transform_mul hα β x' i
    have h2 := congrArg τ (sum_transform_mul hα β x i)
    rw [map_sum] at h2
    simp only [map_mul, map_pow, map_natCast, show τ α⁻¹ = a ^ Q from hτa, hτβ] at h2
    have hb : β ^ i.val * (β ^ Q) ^ i.val = α ^ (s * i.val) := by
      rw [← pow_mul, ← pow_add, show i.val + Q * i.val = (Q + 1) * i.val by ring, pow_mul, hs,
        ← pow_mul]
    have hsa : α ^ (s * i.val) * a ^ (i.val * s) = 1 := by
      rw [mul_comm i.val, ← mul_pow, mul_inv_cancel₀ hα0, one_pow]
    calc (n : M) ^ 2 * (τ (x i) * x' i)
        = (n * (β ^ Q) ^ i.val * τ (x i)) * (n * β ^ i.val * x' i) * a ^ (i.val * s) := by
          linear_combination (n : M) ^ 2 * τ (x i) * x' i * hsa.symm +
            (n : M) ^ 2 * τ (x i) * x' i * a ^ (i.val * s) * (hb.symm.trans rfl)
      _ = (∑ k, τ (transform α β x k) * (a ^ Q) ^ (i.val * k.val)) *
            (∑ l, transform α β x' l * a ^ (i.val * l.val)) * a ^ (i.val * s) := by
          rw [h1, h2]
      _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← pow_mul]
          ring_nf
  have htot : (n : M) ^ 2 * ∑ i, τ (x i) * x' i = 0 := by
    rw [Finset.mul_sum]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.mul_sum]
    by_cases hkl : ((s + Q * k.val + l.val : ℕ) : ZMod n) = 0
    · rcases hvan k l hkl with h | h <;> simp [h]
    · rw [ZMod.natCast_eq_zero_iff] at hkl
      have : ∑ i : ZMod n, a ^ (i.val * (s + Q * k.val + l.val)) = 0 := by
        have hsum := sum_pow_val_eq_zero (n := n) (γ := a ^ (s + Q * k.val + l.val)) (by
          rw [← pow_mul, mul_comm, pow_mul, hα.inv.pow_eq_one, one_pow]) (by
          rwa [Ne, hα.inv.pow_eq_one_iff_dvd])
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm]
      rw [this, mul_zero]
  rcases mul_eq_zero.1 htot with h | h
  · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) hN
  · exact h

end ConstacyclicCode.Fourier
