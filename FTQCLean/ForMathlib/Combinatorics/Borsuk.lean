/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.FranklWilson
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Prime

/-!
# A counterexample to Borsuk's conjecture

Borsuk asked (1933) whether every bounded set in `ℝ^d` can be partitioned into `d + 1` sets of
smaller diameter. Kahn and Kalai (1993) showed that the answer is no in high dimension.

**Theorem** (`Borsuk.not_borsuk`). In `ℝ^2278` there is a finite set `S` of diameter `68` such
that every partition of `S` into `2279` parts has a part containing two points at distance `68`;
so `S` cannot be split into `2279` pieces of smaller diameter.

**Construction** (Kahn–Kalai, in Nilli's form). Let `p` be a prime, `m = 4p - 1`, and for a
`(2p - 1)`-subset `A` of `[m]` let `u_A ∈ {±1}^{4p}` be `1` in coordinate `0` and `±1` according
to membership in `A` elsewhere. Put `w_A = (u_A(i) u_A(j))_{i < j} ∈ ℝ^{C(4p, 2)}`.

* `‖w_A - w_B‖² = (4p)² - ⟪u_A, u_B⟫²` (`Borsuk.dist_sq`), so all distances are at most `4p`,
  with equality exactly for orthogonal `u_A, u_B`.
* `⟪u_A, u_B⟫ = 4 (|A ∩ B| - (p - 1))` (`Borsuk.ip_eq`), so the diameter is attained exactly by
  pairs with `|A ∩ B| = p - 1`.
* A part of smaller diameter is a family of `(2p - 1)`-sets avoiding intersection size `p - 1`;
  by the modular Frankl–Wilson theorem it has at most `∑_{i < p} C(4p - 1, i)` members
  (`FranklWilson.card_le_of_inter_ne`). So at least
  `C(4p - 1, 2p - 1) / ∑_{i < p} C(4p - 1, i)` parts are needed, which grows exponentially
  (roughly like `1.14^{4p}`) and exceeds `C(4p, 2) + 1` for `p = 17`.

## References

* K. Borsuk, *Drei Sätze über die n-dimensionale euklidische Sphäre*, Fund. Math. 20 (1933).
* J. Kahn and G. Kalai, *A counterexample to Borsuk's conjecture*, Bull. Amer. Math. Soc. 29
  (1993).
* A. Nilli, *On Borsuk's problem*, Contemp. Math. 178 (1994).
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Ch. 18.
-/

open Finset Real

namespace Borsuk

/-! ### Sums over pairs `i < j` -/

/-- The pairs `i < j` of a linearly ordered index type. -/
abbrev D (κ : Type*) [LinearOrder κ] := {x : κ × κ // x.1 < x.2}

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- A symmetric double sum is its diagonal plus twice the sum over pairs `i < j`. -/
theorem sum_sum_eq (f : κ → κ → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * ∑ e : D κ, f e.val.1 e.val.2 := by
  have hD : ∑ e : D κ, f e.val.1 e.val.2 = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [← Finset.sum_subtype (univ.filter fun x : κ × κ => x.1 < x.2) (by simp)
      (fun x => f x.1 x.2), sum_filter, Fintype.sum_prod_type]
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) +
      (if i = j then f i i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le, hf i j]
  have h2 : ∑ i, ∑ j, (if j < i then f j i else 0) = ∑ i, ∑ j, if i < j then f i j else 0 :=
    sum_comm
  calc ∑ i, ∑ j, f i j
      = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f j i else 0) +
          (if i = j then f i i else 0)) := sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
            hsplit i j
    _ = (∑ i, ∑ j, if i < j then f i j else 0) + (∑ i, ∑ j, if j < i then f j i else 0) +
          ∑ i, ∑ j, (if i = j then f i i else 0) := by
        simp only [sum_add_distrib]
    _ = _ := by rw [h2, ← hD]; simp only [sum_ite_eq, mem_univ, ↓reduceIte]; ring

theorem two_mul_card_D : 2 * (Fintype.card (D κ) : ℝ) =
    (Fintype.card κ : ℝ) ^ 2 - Fintype.card κ := by
  have h := sum_sum_eq (κ := κ) (fun _ _ => (1 : ℝ)) fun _ _ => rfl
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  rw [sq]; linarith

theorem card_D : Fintype.card (D κ) = (Fintype.card κ).choose 2 := by
  have h := two_mul_card_D (κ := κ)
  have h' : 2 * Fintype.card (D κ) + Fintype.card κ = Fintype.card κ * Fintype.card κ := by
    have : (2 * (Fintype.card (D κ) : ℝ) + Fintype.card κ) =
        (Fintype.card κ : ℝ) * Fintype.card κ := by rw [h]; ring
    exact_mod_cast this
  rw [Nat.choose_two_right]
  have : Fintype.card κ * (Fintype.card κ - 1) = 2 * Fintype.card (D κ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
    · rw [h0] at h' ⊢; simp at h' ⊢; omega
    · have : Fintype.card κ * (Fintype.card κ - 1) + Fintype.card κ =
          Fintype.card κ * Fintype.card κ := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
      omega
  omega

/-! ### The tensor-square map -/

/-- The vector `(x i x j)_{i < j}`. -/
noncomputable def tens (x : κ → ℝ) : EuclideanSpace ℝ (D κ) :=
  WithLp.toLp 2 fun e => x e.val.1 * x e.val.2

/-- **The distance formula.** For `±1` vectors `x, y` of length `n`,
`‖x ⊗ x - y ⊗ y‖² = n² - ⟪x, y⟫²` (restricted to pairs `i < j`). -/
theorem dist_sq (x y : κ → ℝ) (hx : ∀ i, x i ^ 2 = 1) (hy : ∀ i, y i ^ 2 = 1) :
    dist (tens x) (tens y) ^ 2 = (Fintype.card κ : ℝ) ^ 2 - (∑ i, x i * y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  set z := fun i => x i * y i
  have hterm : ∀ e : D κ, (tens x e - tens y e) ^ 2 = 2 - 2 * (z e.val.1 * z e.val.2) := by
    intro e
    simp only [tens, z]
    have h1 := hx e.val.1; have h2 := hx e.val.2; have h3 := hy e.val.1; have h4 := hy e.val.2
    linear_combination (x e.val.2 ^ 2) * h1 + h2 + (y e.val.2 ^ 2) * h3 + h4
  have hz : ∀ i, z i ^ 2 = 1 := fun i => by simp only [z]; rw [mul_pow, hx, hy, one_mul]
  have hsq : (∑ i, z i) ^ 2 = Fintype.card κ + 2 * ∑ e : D κ, z e.val.1 * z e.val.2 := by
    rw [sq, sum_mul_sum, sum_sum_eq (fun i j => z i * z j) fun i j => mul_comm _ _]
    simp only [← sq, hz, sum_const, card_univ, nsmul_eq_mul, mul_one]
  simp only [Real.dist_eq, sq_abs]
  rw [sum_congr rfl fun e _ => hterm e, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum]
  have hD := two_mul_card_D (κ := κ)
  change _ = _ - (∑ i, z i) ^ 2
  rw [hsq]
  linarith

theorem dist_le (x y : κ → ℝ) (hx : ∀ i, x i ^ 2 = 1) (hy : ∀ i, y i ^ 2 = 1) :
    dist (tens x) (tens y) ≤ Fintype.card κ := by
  have h := dist_sq x y hx hy
  have : dist (tens x) (tens y) ^ 2 ≤ (Fintype.card κ : ℝ) ^ 2 := by
    rw [h]; nlinarith [sq_nonneg (∑ i, x i * y i)]
  exact abs_le_of_sq_le_sq' this (Nat.cast_nonneg _) |>.2

theorem dist_eq_of_ip_eq_zero (x y : κ → ℝ) (hx : ∀ i, x i ^ 2 = 1) (hy : ∀ i, y i ^ 2 = 1)
    (h0 : ∑ i, x i * y i = 0) : dist (tens x) (tens y) = Fintype.card κ := by
  have h := dist_sq x y hx hy
  rw [h0] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  exact (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).1 h

/-! ### The sign vectors -/

variable {m : ℕ}

/-- `±1` according to membership in `A`. -/
def sgn (A : Finset (Fin m)) (i : Fin m) : ℝ := 2 * (if i ∈ A then 1 else 0) - 1

/-- The vector `u_A ∈ {±1}^{m+1}`: `1` in coordinate `0`, then the signs of `A`. -/
def u (A : Finset (Fin m)) : Fin (m + 1) → ℝ := Fin.cons 1 (sgn A)

theorem u_sq (A : Finset (Fin m)) (i : Fin (m + 1)) : u A i ^ 2 = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [u]
  · simp only [u, Fin.cons_succ, sgn]
    split_ifs <;> norm_num

/-- `⟪u_A, u_B⟫ = 1 + m + 4 |A ∩ B| - 2 |A| - 2 |B|`. -/
theorem ip_eq (A B : Finset (Fin m)) :
    ∑ i, u A i * u B i = 1 + m + 4 * #(A ∩ B) - 2 * #A - 2 * #B := by
  rw [Fin.sum_univ_succ]
  simp only [u, Fin.cons_zero, Fin.cons_succ, mul_one, sgn]
  have hexp : ∀ i : Fin m, (2 * (if i ∈ A then (1 : ℝ) else 0) - 1) *
      (2 * (if i ∈ B then 1 else 0) - 1) = 4 * (if i ∈ A ∩ B then 1 else 0) -
        2 * (if i ∈ A then 1 else 0) - 2 * (if i ∈ B then 1 else 0) + 1 := by
    intro i
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB] <;> norm_num
  simp only [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [filter_mem_eq_inter, univ_inter]
  ring

/-! ### The counterexample -/

/-- The point set: `w_A` for the `k`-subsets `A` of `[m]`. -/
noncomputable def S (m k : ℕ) : Finset (EuclideanSpace ℝ (D (Fin (m + 1)))) :=
  (powersetCard k (univ : Finset (Fin m))).image fun A => tens (u A)

/-- **The general counterexample.** Let `p` be a prime and `K` a number with
`K ∑_{i < p} C(4p - 1, i) < C(4p - 1, 2p - 1)`. Then the set `S` in `ℝ^{C(4p, 2)}` has all
distances at most `4p`, and every colouring of it with `K` colours has two points of the same
colour at distance `4p`. -/
theorem exists_mono_diam {p : ℕ} [hp : Fact p.Prime] {K : ℕ}
    (hK : K * ∑ i ∈ range p, (4 * p - 1).choose i < (4 * p - 1).choose (2 * p - 1)) :
    (∀ x ∈ S (4 * p - 1) (2 * p - 1), ∀ y ∈ S (4 * p - 1) (2 * p - 1), dist x y ≤ 4 * p) ∧
      ∀ c : EuclideanSpace ℝ (D (Fin (4 * p - 1 + 1))) → Fin K,
        ∃ x ∈ S (4 * p - 1) (2 * p - 1), ∃ y ∈ S (4 * p - 1) (2 * p - 1),
          c x = c y ∧ dist x y = 4 * p := by
  have hp2 := hp.out.two_le
  have hn : ((4 * p - 1 + 1 : ℕ) : ℝ) = 4 * p := by
    rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
  refine ⟨fun x hx y hy => ?_, fun c => ?_⟩
  · obtain ⟨A, -, rfl⟩ := mem_image.1 hx
    obtain ⟨B, -, rfl⟩ := mem_image.1 hy
    have := dist_le (u A) (u B) (u_sq A) (u_sq B)
    rwa [Fintype.card_fin, hn] at this
  · by_contra hcon
    push Not at hcon
    set 𝒢 := powersetCard (2 * p - 1) (univ : Finset (Fin (4 * p - 1)))
    -- each colour class avoids intersection size `p - 1`
    have hclass : ∀ k : Fin K, #(𝒢.filter fun A => c (tens (u A)) = k) ≤
        ∑ i ∈ range p, (4 * p - 1).choose i := by
      intro k
      have := FranklWilson.card_le_of_inter_ne (ι := Fin (4 * p - 1)) (p := p)
        (F := 𝒢.filter fun A => c (tens (u A)) = k)
        (fun A hA => (mem_powersetCard.1 (mem_filter.1 hA).1).2) (fun A hA B hB hAB hAB' => by
          have hA' := mem_filter.1 hA
          have hB' := mem_filter.1 hB
          have hAk := (mem_powersetCard.1 hA'.1).2
          have hBk := (mem_powersetCard.1 hB'.1).2
          have hip : ∑ i, u A i * u B i = 0 := by
            rw [ip_eq, hAk, hBk, hAB']
            have h1 : ((2 * p - 1 : ℕ) : ℝ) = 2 * p - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have h2 : ((4 * p - 1 : ℕ) : ℝ) = 4 * p - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have h3 : ((p - 1 : ℕ) : ℝ) = p - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [h1, h2, h3]; ring
          have hd := dist_eq_of_ip_eq_zero (u A) (u B) (u_sq A) (u_sq B) hip
          rw [Fintype.card_fin, hn] at hd
          refine hcon _ (mem_image_of_mem _ hA'.1) _ (mem_image_of_mem _ hB'.1)
            (hA'.2.trans hB'.2.symm) hd)
      rwa [Fintype.card_fin] at this
    have hcard : #𝒢 = ∑ k : Fin K, #(𝒢.filter fun A => c (tens (u A)) = k) :=
      card_eq_sum_card_fiberwise fun A _ => mem_univ _
    have hle := sum_le_sum fun k (_ : k ∈ univ) => hclass k
    rw [← hcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, card_powersetCard,
      card_univ, Fintype.card_fin] at hle
    omega

/-- The dimension of the counterexample: `C(68, 2) = 2278`. -/
theorem card_D_68 : Fintype.card (D (Fin 68)) = 2278 := by rw [card_D, Fintype.card_fin]; rfl

/-- **Borsuk's conjecture fails in dimension `C(68, 2) = 2278`**: some finite set in
`ℝ^{D(68)}`, a Euclidean space of dimension `2278`, has diameter `68` attained within one part of
every partition into `2279` parts. -/
theorem not_borsuk :
    ∃ S : Finset (EuclideanSpace ℝ (D (Fin 68))),
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 68) ∧
      ∀ c : EuclideanSpace ℝ (D (Fin 68)) → Fin (Fintype.card (D (Fin 68)) + 1),
        ∃ x ∈ S, ∃ y ∈ S, c x = c y ∧ dist x y = 68 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have h := exists_mono_diam (p := 17) (K := Fintype.card (D (Fin 68)) + 1) (by
    rw [card_D_68]
    simp only [sum_range_succ, sum_range_zero]
    norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial])
  norm_num at h
  exact ⟨_, h.1, h.2⟩

end Borsuk
