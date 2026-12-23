/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The leftover hash lemma: universal hashing extracts nearly uniform bits

Let `f : H → X → Y` be a family of hash functions, indexed by a finite set `H` of seeds chosen
uniformly. It is *2-universal* if `Pr_h[f h x = f h x'] ≤ 1/|Y|` for all `x ≠ x'`
(`LeftoverHash.IsUniversal`). Let `X` have distribution `p` with collision probability
`CP(p) = ∑ₓ p(x)²`, and let `q(h, y) = Pr[seed = h, f h X = y]`.

**Theorem** (`LeftoverHash.leftover_hash`; Impagliazzo–Levin–Luby 1989, Håstad–Impagliazzo–
Levin–Luby 1999). `∑_{h,y} |q(h, y) - 1/(|H||Y|)| ≤ √(|Y| · CP(p))`. So the seed together
with the hashed value is `½ √(|Y| CP(p))`-close to uniform in statistical distance. If `X` has
min-entropy `k` (`p ≤ 2^{-k}`, so `CP(p) ≤ 2^{-k}`) and `|Y| = 2^m`, the distance is
`½ · 2^{-(k-m)/2}` (`LeftoverHash.leftover_hash_minEntropy`).

**Proof.** The collision probability of `q` is `(Pr_{h,x,x'}[f h x = f h x'])/|H| ≤
(CP(p) + 1/|Y|)/|H|` by universality (`LeftoverHash.collision_le`). For any distribution `q` on
`N` points, Cauchy–Schwarz gives `(∑|q - 1/N|)² ≤ N ∑ (q - 1/N)² = N CP(q) - 1`
(`LeftoverHash.l1_sq_le`).

**Example** (`LeftoverHash.linear_isUniversal`): the linear maps `x ↦ A x` over `𝔽₂`, with `A` a
uniformly random `m × n` matrix, form a 2-universal family.

## References

* R. Impagliazzo, L. Levin and M. Luby, *Pseudo-random generation from one-way functions*,
  STOC 1989.
* J. Håstad, R. Impagliazzo, L. Levin and M. Luby, *A pseudorandom generator from any one-way
  function*, SIAM J. Comput. 28 (1999).
* C. H. Bennett, G. Brassard, C. Crépeau and U. Maurer, *Generalized privacy amplification*,
  IEEE Trans. Inf. Theory 41 (1995).
* S. Vadhan, *Pseudorandomness*, Found. Trends Theor. Comput. Sci. 7 (2012), §6.2.
-/

open Finset Real

namespace LeftoverHash

variable {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The fraction of seeds on which `x` and `x'` collide. -/
noncomputable def collide (f : H → X → Y) (x x' : X) : ℝ :=
  (#(univ.filter fun h => f h x = f h x') : ℝ) / Fintype.card H

/-- 2-universality. -/
def IsUniversal (f : H → X → Y) : Prop :=
  ∀ x x', x ≠ x' → collide f x x' ≤ 1 / Fintype.card Y

/-- The collision probability of a distribution. -/
def CP {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ a, p a ^ 2

/-- The joint distribution of the seed and the hashed value. -/
noncomputable def q (f : H → X → Y) (p : X → ℝ) (hy : H × Y) : ℝ :=
  (∑ x ∈ univ.filter (fun x => f hy.1 x = hy.2), p x) / Fintype.card H

theorem q_sum [Nonempty H] (f : H → X → Y) (p : X → ℝ) (hp : ∑ x, p x = 1) :
    ∑ hy, q f p hy = 1 := by
  simp only [q, ← Finset.sum_div, Fintype.sum_prod_type]
  have : ∀ h, ∑ y, ∑ x ∈ univ.filter (fun x => f h x = y), p x = 1 := fun h => by
    rw [sum_fiberwise univ (f h) p, hp]
  simp only [this, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- **Collision probability of the hashed output.** -/
theorem collision_le [Nonempty H] {f : H → X → Y} (hf : IsUniversal f) (p : X → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) :
    CP (q f p) ≤ (CP p + 1 / Fintype.card Y) / Fintype.card H := by
  classical
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  -- `∑_y (∑_{f h x = y} p x)² = ∑_{x,x'} p x p x' [f h x = f h x']`
  have hsq : ∀ h, ∑ y, (∑ x ∈ univ.filter (fun x => f h x = y), p x) ^ 2 =
      ∑ x, ∑ x', if f h x = f h x' then p x * p x' else 0 := by
    intro h
    have : ∀ x, ∑ x', (if f h x = f h x' then p x * p x' else 0) =
        p x * ∑ x' ∈ univ.filter (fun x' => f h x' = f h x), p x' := by
      intro x
      rw [mul_sum, sum_filter]
      exact sum_congr rfl fun x' _ => by
        by_cases e : f h x = f h x' <;> simp [e, eq_comm]
    simp only [this]
    rw [← sum_fiberwise univ (f h) (fun x => p x * ∑ x' ∈ univ.filter
      (fun x' => f h x' = f h x), p x')]
    refine sum_congr rfl fun y _ => ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
  have hCP : CP (q f p) = (∑ x, ∑ x', p x * p x' * collide f x x') / Fintype.card H := by
    have hnum : ∀ x x', ∑ h, (if f h x = f h x' then p x * p x' else 0) =
        p x * p x' * #(univ.filter fun h => f h x = f h x') := by
      intro x x'; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    simp only [CP, q, div_pow, ← Finset.sum_div, Fintype.sum_prod_type, hsq, collide]
    rw [sum_comm, sum_congr rfl fun x _ => sum_comm]
    simp only [hnum, mul_div_assoc', ← Finset.sum_div, div_div, sq]
  rw [hCP]
  refine div_le_div_of_nonneg_right ?_ hH.le
  have hcol : ∀ x x', p x * p x' * collide f x x' ≤
      (if x = x' then p x * p x' else 0) + p x * p x' / Fintype.card Y := by
    intro x x'
    by_cases e : x = x'
    · subst e
      have h1 : collide f x x = 1 := by
        have : univ.filter (fun h => f h x = f h x) = univ := filter_true_of_mem fun _ _ => rfl
        unfold collide
        rw [this, card_univ]
        exact div_self hH.ne'
      simp only [h1, ↓reduceIte, mul_one]
      have : 0 ≤ p x * p x / Fintype.card Y := by
        have := hp0 x; positivity
      linarith
    · simp only [e, ↓reduceIte, zero_add]
      have := mul_le_mul_of_nonneg_left (hf x x' e) (mul_nonneg (hp0 x) (hp0 x'))
      rwa [mul_one_div] at this
  calc ∑ x, ∑ x', p x * p x' * collide f x x'
      ≤ ∑ x, ∑ x', ((if x = x' then p x * p x' else 0) + p x * p x' / Fintype.card Y) :=
        sum_le_sum fun x _ => sum_le_sum fun x' _ => hcol x x'
    _ = CP p + 1 / Fintype.card Y := by
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← Finset.sum_div,
          ← mul_sum, ← sum_mul, hp, CP, sq, one_mul]

/-- **Cauchy–Schwarz for distance to uniform**: `(∑|q - 1/N|)² ≤ N CP(q) - 1`. -/
theorem l1_sq_le {α : Type*} [Fintype α] [Nonempty α] (r : α → ℝ) (hr : ∑ a, r a = 1) :
    (∑ a, |r a - 1 / Fintype.card α|) ^ 2 ≤ Fintype.card α * CP r - 1 := by
  set N := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun a => |r a - 1 / N|)
  simp only [sq_abs, card_univ] at hcs
  have hexp : ∑ a, (r a - 1 / N) ^ 2 = CP r - 1 / N := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hr, sum_const,
      card_univ, nsmul_eq_mul, CP]
    field_simp
    ring
  rw [hexp] at hcs
  calc _ ≤ N * (CP r - 1 / N) := hcs
    _ = N * CP r - 1 := by field_simp

/-- **The leftover hash lemma.** -/
theorem leftover_hash [Nonempty H] [Nonempty Y] {f : H → X → Y} (hf : IsUniversal f)
    (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) :
    ∑ hy, |q f p hy - 1 / (Fintype.card H * Fintype.card Y)| ≤
      Real.sqrt (Fintype.card Y * CP p) := by
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hN : (Fintype.card (H × Y) : ℝ) = Fintype.card H * Fintype.card Y := by
    simp [Fintype.card_prod]
  have h1 := l1_sq_le (q f p) (q_sum f p hp)
  rw [hN] at h1
  have h2 := collision_le hf p hp0 hp
  have h3 : (Fintype.card H : ℝ) * Fintype.card Y * CP (q f p) - 1 ≤
      Fintype.card Y * CP p := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity :
      (0 : ℝ) ≤ Fintype.card H * Fintype.card Y)
    calc _ ≤ (Fintype.card H : ℝ) * Fintype.card Y *
          ((CP p + 1 / Fintype.card Y) / Fintype.card H) - 1 := by linarith
      _ = _ := by field_simp; ring
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- **Leftover hash lemma, min-entropy form**: if `p ≤ 2^{-k}` and `|Y| = 2^m`, the joint
distribution is within `2^{-(k-m)/2}` of uniform in `ℓ₁`. -/
theorem leftover_hash_minEntropy [Nonempty H] [Nonempty Y] {f : H → X → Y} (hf : IsUniversal f)
    (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) {k m : ℕ} (hk : ∀ x, p x ≤ 2⁻¹ ^ k)
    (hm : Fintype.card Y = 2 ^ m) :
    ∑ hy, |q f p hy - 1 / (Fintype.card H * Fintype.card Y)| ≤
      Real.sqrt (2 ^ m * 2⁻¹ ^ k) := by
  refine (leftover_hash hf p hp0 hp).trans (Real.sqrt_le_sqrt ?_)
  rw [hm]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc CP p = ∑ x, p x * p x := by simp [CP, sq]
    _ ≤ ∑ x, 2⁻¹ ^ k * p x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hk x) (hp0 x)
    _ = 2⁻¹ ^ k := by rw [← mul_sum, hp, mul_one]

/-! ### Random linear maps over `𝔽₂` are 2-universal -/

/-- Flipping coordinate `i` changes `r ⬝ v` by `vᵢ`. -/
theorem card_dot_eq_zero {n : ℕ} (v : Fin n → ZMod 2) (hv : v ≠ 0) :
    2 * #(univ.filter fun r : Fin n → ZMod 2 => r ⬝ᵥ v = 0) = 2 ^ n := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hvi : v i = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hi
  set e : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun r => r + Pi.single i 1
  have he : ∀ r, e r ⬝ᵥ v = r ⬝ᵥ v + 1 := by
    intro r
    simp only [e, add_dotProduct, single_dotProduct, one_mul, hvi]
  have hinv : ∀ r, e (e r) = r := by
    intro r
    simp only [e, add_assoc, ← Pi.single_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, Pi.single_zero, add_zero]
  have hcard : #(univ.filter fun r : Fin n → ZMod 2 => r ⬝ᵥ v = 0) =
      #(univ.filter fun r : Fin n → ZMod 2 => ¬ r ⬝ᵥ v = 0) := by
    refine card_bij' (fun r _ => e r) (fun r _ => e r) (fun r hr => ?_) (fun r hr => ?_)
      (fun r _ => hinv r) (fun r _ => hinv r)
    · simp only [mem_filter, mem_univ, true_and] at hr ⊢
      rw [he, hr]; decide
    · simp only [mem_filter, mem_univ, true_and] at hr ⊢
      rw [he]
      have : ∀ a : ZMod 2, a ≠ 0 → a + 1 = 0 := by decide
      exact this _ hr
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod 2)))
    (fun r => r ⬝ᵥ v = 0)
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at htot
  omega

/-- The hash family `x ↦ A x` indexed by `m × n` matrices over `𝔽₂`. -/
def linHash (m n : ℕ) (A : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun j => A j ⬝ᵥ x

/-- **Random linear maps over `𝔽₂` are 2-universal.** -/
theorem linear_isUniversal (m n : ℕ) : IsUniversal (linHash m n) := by
  intro x x' hxx'
  have hv : x - x' ≠ 0 := sub_ne_zero.mpr hxx'
  set Z := univ.filter fun r : Fin n → ZMod 2 => r ⬝ᵥ (x - x') = 0
  have hset : (univ.filter fun A : Fin m → Fin n → ZMod 2 => linHash m n A x = linHash m n A x')
      = Fintype.piFinset fun _ => Z := by
    ext A
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Z, dotProduct_sub,
      sub_eq_zero]
    exact funext_iff
  have hZ := card_dot_eq_zero (x - x') hv
  simp only [collide, hset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, ZMod.card]
  push_cast
  have hZ' : (#Z : ℝ) = 2 ^ n / 2 := by
    have : (2 : ℝ) * #Z = 2 ^ n := by exact_mod_cast hZ
    linarith
  rw [hZ']
  apply le_of_eq
  field_simp
  rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
end LeftoverHash
