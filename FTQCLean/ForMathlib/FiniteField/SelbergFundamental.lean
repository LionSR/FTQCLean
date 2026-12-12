/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.BigOperators.Field

/-!
# The fundamental theorem of the Selberg sieve

Mathlib (`Mathlib.NumberTheory.SelbergSieve`) sets up a sieve problem `s : BoundingSieve`
(`#{n ∈ A | d ∣ n} = ν(d) X + R_d`), proves that Λ² weights give an upper bound sieve, and
diagonalises the main term:
`∑_{d ∣ P} λ_d ν(d) = ∑_{l ∣ P} g(l)⁻¹ (∑_{l ∣ d ∣ P} ν(d) w_d)²`. Here we choose the optimal
weights and bound the error, obtaining for every level `D ≥ 1`

`∑_{(n, P) = 1} a_n ≤ X / S(D) + ∑_{d ∣ P, d ≤ D²} τ(d)² |R_d|`,  `S(D) = ∑_{l ∣ P, l ≤ D} g(l)`.

## Construction

* Put `y_l = μ(l) g(l) / S(D)` for `l ∣ P`, `l ≤ D`, and `y_l = 0` otherwise, and recover the
  weights by Möbius inversion upwards in the divisor lattice of `P`:
  `w_d = ν(d)⁻¹ ∑_{d ∣ l ∣ P} μ(l/d) y_l` (`sum_nu_w`).
* Then `w_1 = ∑ μ(l) y_l = 1` (`w_one`) and the main term is `∑ g(l)⁻¹ y_l² = 1 / S(D)`
  (`mainSum_eq`).
* **`|w_d| ≤ 1`** (`abs_w_le`): `|w_d| ≤ ν(d)⁻¹ g(d) ∑_{d ∣ l ≤ D} g(l/d) / S(D)`, and
  `ν(d)⁻¹ g(d) = ∑_{e ∣ d} g(e)`; the products `e · l/d` are distinct divisors of `P` up to `D`,
  so the double sum is at most `S(D)` (`prod_le`).
* `w_d = 0` for `d > D`, so `λ_d = ∑_{[d₁, d₂] = d} w_{d₁} w_{d₂}` vanishes for `d > D²` and is
  bounded by `τ(d)²`.

## Main results

* `SelbergFundamental.w_one`, `SelbergFundamental.mainSum_eq`, `SelbergFundamental.abs_w_le`.
* `SelbergFundamental.siftedSum_le`: the fundamental theorem.

## References

* D. R. Heath-Brown, *Lectures on sieves*.
* A. Selberg, *On an elementary method in the theory of primes* (1947).
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace SelbergFundamental

variable (s : BoundingSieve)

/-- Möbius inversion upwards in the divisor lattice of `P`: `∑_{l ∣ d ∣ l'} μ(l'/d) = [l = l']`
for `l ∣ l'`. -/
lemma sum_moebius_between {l l' : ℕ} (hll' : l ∣ l') (hl' : l' ∣ s.prodPrimes) :
    ∑ d ∈ Nat.divisors s.prodPrimes with l ∣ d ∧ d ∣ l', (μ (l' / d) : ℝ) =
      if l = l' then 1 else 0 := by
  have hP := prodPrimes_ne_zero (s := s)
  have hl'0 : l' ≠ 0 := ne_zero_of_dvd_ne_zero hP hl'
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hl'0 hll'
  have hbij : ∑ d ∈ Nat.divisors s.prodPrimes with l ∣ d ∧ d ∣ l', (μ (l' / d) : ℝ) =
      ∑ e ∈ Nat.divisors (l' / l), (μ e : ℝ) := by
    refine sum_nbij' (fun d => l' / d) (fun e => l' / e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨_, _⟩, ⟨k, hk⟩, hdl'⟩ := hd
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj⟩ := hdl'
        subst hk
        have hlk : 0 < l * k := Nat.pos_of_ne_zero (by
          intro h; rw [h, zero_mul] at hj; exact hl'0 hj)
        rw [hj, Nat.mul_div_cancel_left j hlk, mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hl0)]
        exact Dvd.intro_left k rfl
      · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hl'0) hll')
          (Nat.pos_of_ne_zero hl0)).ne'
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he ⊢
      obtain ⟨he, _⟩ := he
      have hel' : e ∣ l' := he.trans (Nat.div_dvd_of_dvd hll')
      refine ⟨⟨(Nat.div_dvd_of_dvd hel').trans hl', hP⟩, ?_, Nat.div_dvd_of_dvd hel'⟩
      obtain ⟨j, hj⟩ := he
      obtain ⟨k, hk⟩ := hll'
      subst hk
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hl0)] at hj
      subst hj
      rw [mul_comm e j, ← mul_assoc, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by
        rintro rfl; simp_all))]
      exact Dvd.intro j rfl
    · intro d hd
      simp only [mem_filter] at hd
      exact Nat.div_div_self hd.2.2 hl'0
    · intro e he
      simp only [Nat.mem_divisors] at he
      exact Nat.div_div_self (he.1.trans (Nat.div_dvd_of_dvd hll')) hl'0
    · intro d _; rfl
  rw [hbij]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (l' / l)) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  rw [h']
  have : l' / l = 1 ↔ l = l' := by
    constructor
    · intro h1
      exact (Nat.eq_of_dvd_of_div_eq_one hll' h1)
    · rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hl0)
  simp only [this]

variable (D : ℝ)

/-- The divisors `l ∣ P` with `l ≤ D`. -/
noncomputable def T : Finset ℕ := {l ∈ Nat.divisors s.prodPrimes | (l : ℝ) ≤ D}

/-- `S(D) = ∑_{l ∣ P, l ≤ D} g(l)`, the reciprocal of the optimal main term. -/
noncomputable def Ssum : ℝ := ∑ l ∈ T s D, s.selbergTerms l

/-- The optimal values of the diagonal variables `y_l = μ(l) g(l) / S`. -/
noncomputable def yv (l : ℕ) : ℝ := if l ∈ T s D then (μ l : ℝ) * s.selbergTerms l / Ssum s D else 0

/-- The Selberg weights, obtained from `y` by Möbius inversion. -/
noncomputable def w (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * ∑ l ∈ Nat.divisors s.prodPrimes with d ∣ l, (μ (l / d) : ℝ) * yv s D l
  else 0

/-- `∑_{l ∣ d ∣ P} ν(d) w(d) = y_l`. -/
lemma sum_nu_w {l : ℕ} (hl : l ∣ s.prodPrimes) :
    ∑ d ∈ Nat.divisors s.prodPrimes, (if l ∣ d then s.nu d * w s D d else 0) = yv s D l := by
  have hP := prodPrimes_ne_zero (s := s)
  have h1 : ∀ d ∈ Nat.divisors s.prodPrimes, (if l ∣ d then s.nu d * w s D d else 0) =
      ∑ l' ∈ Nat.divisors s.prodPrimes,
        (if l ∣ d ∧ d ∣ l' then (μ (l' / d) : ℝ) * yv s D l' else 0) := by
    intro d hd
    have hdP := Nat.dvd_of_mem_divisors hd
    simp only [w, hdP, ↓reduceIte]
    rw [← mul_assoc, mul_inv_cancel₀ (nu_ne_zero hdP), one_mul]
    split_ifs with hld
    · rw [sum_filter]
      refine sum_congr rfl fun l' _ => ?_
      by_cases h : d ∣ l' <;> simp [h, hld]
    · simp [hld]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ l' ∈ Nat.divisors s.prodPrimes, ∑ d ∈ Nat.divisors s.prodPrimes,
      (if l ∣ d ∧ d ∣ l' then (μ (l' / d) : ℝ) * yv s D l' else 0) =
        if l = l' then yv s D l' else 0 := by
    intro l' hl'
    rw [← sum_filter, ← sum_mul]
    by_cases hll' : l ∣ l'
    · rw [sum_moebius_between s hll' (Nat.dvd_of_mem_divisors hl')]
      split_ifs <;> simp
    · have : {d ∈ Nat.divisors s.prodPrimes | l ∣ d ∧ d ∣ l'} = ∅ := by
        rw [filter_eq_empty_iff]
        rintro d _ ⟨h1, h2⟩
        exact hll' (h1.trans h2)
      rw [this, sum_empty, zero_mul]
      have : l ≠ l' := fun h => hll' (h ▸ dvd_rfl)
      simp [this]
  rw [sum_congr rfl h2, sum_ite_eq]
  simp only [Nat.mem_divisors.mpr ⟨hl, hP⟩, ↓reduceIte]

variable {D}

lemma one_mem_T (hD : 1 ≤ D) : 1 ∈ T s D := by
  simp only [T, mem_filter, Nat.mem_divisors, one_dvd, true_and, Nat.cast_one]
  exact ⟨prodPrimes_ne_zero, hD⟩

lemma Ssum_pos (hD : 1 ≤ D) : 0 < Ssum s D := by
  refine sum_pos (fun l hl => selbergTerms_pos ?_) ⟨1, one_mem_T s hD⟩
  exact Nat.dvd_of_mem_divisors (mem_filter.mp hl).1

lemma mem_T_dvd {l : ℕ} (hl : l ∈ T s D) : l ∣ s.prodPrimes :=
  Nat.dvd_of_mem_divisors (mem_filter.mp hl).1

lemma squarefree_of_mem_T {l : ℕ} (hl : l ∈ T s D) : Squarefree l :=
  squarefree_of_dvd_prodPrimes (mem_T_dvd s hl)

/-- The Selberg weights satisfy `w(1) = 1`. -/
lemma w_one (hD : 1 ≤ D) : w s D 1 = 1 := by
  have hS := Ssum_pos s hD
  simp only [w, one_dvd, ↓reduceIte, s.nu_mult.map_one, inv_one, one_mul, Nat.div_one]
  rw [filter_true]
  have : ∀ l ∈ Nat.divisors s.prodPrimes, (μ l : ℝ) * yv s D l =
      if l ∈ T s D then s.selbergTerms l / Ssum s D else 0 := by
    intro l _
    simp only [yv]
    split_ifs with h
    · have hsq : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (squarefree_of_mem_T s h)
      rw [← mul_div_assoc, ← mul_assoc, ← sq, hsq, one_mul]
    · rw [mul_zero]
  rw [sum_congr rfl this, ← sum_filter]
  have hT : {l ∈ Nat.divisors s.prodPrimes | l ∈ T s D} = T s D := by
    ext l; simp only [mem_filter, T]; tauto
  rw [hT, ← sum_div, ← Ssum, div_self hS.ne']

/-- The main term of the Selberg sieve: `∑_{d ∣ P} λ_d ν(d) = 1 / S(D)`. -/
lemma mainSum_eq (hD : 1 ≤ D) : s.mainSum (lambdaSquared (w s D)) = 1 / Ssum s D := by
  have hS := Ssum_pos s hD
  rw [mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  rw [sum_congr rfl fun l hl => by rw [sum_nu_w s D (Nat.dvd_of_mem_divisors hl)]]
  have : ∀ l ∈ Nat.divisors s.prodPrimes, (s.selbergTerms l)⁻¹ * yv s D l ^ 2 =
      if l ∈ T s D then s.selbergTerms l / Ssum s D ^ 2 else 0 := by
    intro l hl
    simp only [yv]
    split_ifs with h
    · have hsq : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (squarefree_of_mem_T s h)
      have hg := (selbergTerms_pos (s := s) (Nat.dvd_of_mem_divisors hl)).ne'
      rw [div_pow, mul_pow, hsq, one_mul]
      field_simp
    · rw [zero_pow two_ne_zero, mul_zero]
  rw [sum_congr rfl this, ← sum_filter]
  have hT : {l ∈ Nat.divisors s.prodPrimes | l ∈ T s D} = T s D := by
    ext l; simp only [mem_filter, T]; tauto
  rw [hT, ← sum_div, ← Ssum]
  field_simp

/-- The weights vanish outside `T`. -/
lemma w_eq_zero {d : ℕ} (hd : d ∉ T s D) : w s D d = 0 := by
  simp only [w]
  split_ifs with hdP
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun l hl => ?_)
    rw [mem_filter] at hl
    have : l ∉ T s D := by
      intro hlT
      apply hd
      simp only [T, mem_filter, Nat.mem_divisors] at hlT ⊢
      refine ⟨⟨hdP, hlT.1.2⟩, le_trans ?_ hlT.2⟩
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hlT)) hl.2
    simp [yv, this]
  · rfl

lemma g_nonneg (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 ≤ s.selbergTerms l :=
  (selbergTerms_pos hl).le

/-- The key combinatorial inequality behind `|w(d)| ≤ 1`:
`(∑_{e ∣ d} g(e)) (∑_{d ∣ l ∈ T} g(l/d)) ≤ S(D)`, since `(e, l) ↦ e · l/d` injects into `T`. -/
lemma prod_le {d : ℕ} (hdT : d ∈ T s D) :
    (∑ e ∈ Nat.divisors s.prodPrimes with e ∣ d, s.selbergTerms e) *
      (∑ l ∈ T s D with d ∣ l, s.selbergTerms (l / d)) ≤ Ssum s D := by
  have hP := prodPrimes_ne_zero (s := s)
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => hP (by
    have := mem_T_dvd s hdT; rw [h] at this; exact Nat.eq_zero_of_zero_dvd this))
  set E := {e ∈ Nat.divisors s.prodPrimes | e ∣ d}
  set L := {l ∈ T s D | d ∣ l}
  have hcop : ∀ l ∈ L, Nat.Coprime d (l / d) := by
    intro l hl
    have hl' := (mem_filter.mp hl)
    have hsq := squarefree_of_mem_T s hl'.1
    rw [← Nat.mul_div_cancel' hl'.2] at hsq
    exact Nat.coprime_of_squarefree_mul hsq
  have hcop' : ∀ x ∈ E ×ˢ L, Nat.Coprime x.1 (x.2 / d) := by
    intro x hx
    rw [mem_product] at hx
    exact (hcop x.2 hx.2).coprime_dvd_left (mem_filter.mp hx.1).2
  rw [sum_mul_sum, ← sum_product']
  have hmul : ∀ x ∈ E ×ˢ L, s.selbergTerms x.1 * s.selbergTerms (x.2 / d) =
      s.selbergTerms (x.1 * (x.2 / d)) := fun x hx =>
    (selbergTerms_isMultiplicative.map_mul_of_coprime (hcop' x hx)).symm
  rw [sum_congr rfl hmul]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * (x.2 / d)) (E ×ˢ L : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only at hxy
    have hx' := mem_product.mp hx
    have hy' := mem_product.mp hy
    have hxd := (mem_filter.mp hx'.1).2
    have hyd := (mem_filter.mp hy'.1).2
    have h1 : Nat.gcd d (x.1 * (x.2 / d)) = x.1 := by
      rw [Nat.Coprime.gcd_mul d (hcop' x hx), Nat.gcd_eq_right hxd,
        Nat.Coprime.gcd_eq_one (hcop x.2 hx'.2), mul_one]
    have h2 : Nat.gcd d (y.1 * (y.2 / d)) = y.1 := by
      rw [Nat.Coprime.gcd_mul d (hcop' y hy), Nat.gcd_eq_right hyd,
        Nat.Coprime.gcd_eq_one (hcop y.2 hy'.2), mul_one]
    have he : x.1 = y.1 := by rw [← h1, ← h2, hxy]
    have hx10 : 0 < x.1 := Nat.pos_of_dvd_of_pos hxd hd0
    rw [he] at hxy
    have hm : x.2 / d = y.2 / d := Nat.eq_of_mul_eq_mul_left (he ▸ hx10) hxy
    have hl : x.2 = y.2 := by
      rw [← Nat.mul_div_cancel' (mem_filter.mp hx'.2).2,
        ← Nat.mul_div_cancel' (mem_filter.mp hy'.2).2, hm]
    exact Prod.ext he hl
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => g_nonneg s k (mem_T_dvd s hk))
  intro k hk
  rw [mem_image] at hk
  obtain ⟨x, hx, rfl⟩ := hk
  have hx' := mem_product.mp hx
  have hl := mem_filter.mp hx'.2
  have hkl : x.1 * (x.2 / d) ∣ x.2 := by
    have := Nat.mul_dvd_mul_right (mem_filter.mp hx'.1).2 (x.2 / d)
    rwa [Nat.mul_div_cancel' hl.2] at this
  have hlT := mem_filter.mp hl.1
  simp only [T, mem_filter, Nat.mem_divisors] at hlT ⊢
  have hx2 : 0 < x.2 := Nat.pos_of_ne_zero (fun h => by
    rw [h] at hlT; exact hP (Nat.eq_zero_of_zero_dvd hlT.1.1))
  refine ⟨⟨hkl.trans hlT.1.1, hP⟩, le_trans ?_ hlT.2⟩
  exact_mod_cast Nat.le_of_dvd hx2 hkl

/-- **The Selberg weights are bounded**: `|w(d)| ≤ 1`. -/
lemma abs_w_le (hD : 1 ≤ D) (d : ℕ) : |w s D d| ≤ 1 := by
  have hS := Ssum_pos s hD
  by_cases hdT : d ∈ T s D
  swap
  · rw [w_eq_zero s hdT, abs_zero]; exact zero_le_one
  have hdP := mem_T_dvd s hdT
  have hν := nu_pos_of_dvd_prodPrimes hdP
  simp only [w, hdP, ↓reduceIte]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hν)]
  -- bound each term
  have hterm : ∀ l ∈ {l ∈ Nat.divisors s.prodPrimes | d ∣ l}, |(μ (l / d) : ℝ) * yv s D l| ≤
      if l ∈ T s D then s.selbergTerms d * s.selbergTerms (l / d) / Ssum s D else 0 := by
    intro l hl
    have hl' := mem_filter.mp hl
    simp only [yv]
    split_ifs with hlT
    · have hsq := squarefree_of_mem_T s hlT
      rw [← Nat.mul_div_cancel' hl'.2] at hsq
      have hcop := Nat.coprime_of_squarefree_mul hsq
      have hg : s.selbergTerms l = s.selbergTerms d * s.selbergTerms (l / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hl'.2]
        exact selbergTerms_isMultiplicative.map_mul_of_coprime hcop
      rw [← hg, abs_mul, abs_div, abs_mul, abs_of_pos hS,
        abs_of_nonneg (g_nonneg s l (mem_T_dvd s hlT))]
      have h1 : |((μ (l / d) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 : |((μ l : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h3 : 0 ≤ s.selbergTerms l / Ssum s D :=
        div_nonneg (g_nonneg s l (mem_T_dvd s hlT)) hS.le
      calc |((μ (l / d) : ℤ) : ℝ)| * (|((μ l : ℤ) : ℝ)| * s.selbergTerms l / Ssum s D)
          ≤ 1 * (1 * s.selbergTerms l / Ssum s D) := by
            rw [mul_div_assoc, mul_div_assoc]
            exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 h3) (by positivity) zero_le_one
        _ = s.selbergTerms l / Ssum s D := by ring
    · simp
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  rw [← sum_filter] at hsum
  have hfil : {l ∈ {l ∈ Nat.divisors s.prodPrimes | d ∣ l} | l ∈ T s D} =
      {l ∈ T s D | d ∣ l} := by
    ext l; simp only [mem_filter, T]; tauto
  rw [hfil] at hsum
  have hgν : s.selbergTerms d * (s.nu d)⁻¹ =
      ∑ e ∈ Nat.divisors s.prodPrimes with e ∣ d, s.selbergTerms e := by
    rw [← sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP, sum_filter]
  have hkey := prod_le s hdT
  calc (s.nu d)⁻¹ * |∑ l ∈ Nat.divisors s.prodPrimes with d ∣ l, (μ (l / d) : ℝ) * yv s D l|
      ≤ (s.nu d)⁻¹ * ∑ l ∈ T s D with d ∣ l,
          s.selbergTerms d * s.selbergTerms (l / d) / Ssum s D :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hν).le
    _ = (s.selbergTerms d * (s.nu d)⁻¹) *
          (∑ l ∈ T s D with d ∣ l, s.selbergTerms (l / d)) / Ssum s D := by
        rw [← sum_div, ← mul_sum]; ring
    _ ≤ Ssum s D / Ssum s D := by
        rw [hgν]; exact div_le_div_of_nonneg_right hkey hS.le
    _ = 1 := div_self hS.ne'

lemma abs_lambdaSquared_le (hD : 1 ≤ D) (d : ℕ) :
    |lambdaSquared (w s D) d| ≤ (#d.divisors : ℝ) ^ 2 := by
  unfold lambdaSquared
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun d1 _ => abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        |if d = d1.lcm d2 then w s D d1 * w s D d2 else 0|
      ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, (1 : ℝ) := by
        refine sum_le_sum fun d1 _ => sum_le_sum fun d2 _ => ?_
        split_ifs
        · rw [abs_mul]
          have := abs_w_le s hD d1
          have := abs_w_le s hD d2
          nlinarith [abs_nonneg (w s D d1), abs_nonneg (w s D d2)]
        · simp
    _ = (#d.divisors : ℝ) ^ 2 := by simp [sq]

lemma lambdaSquared_eq_zero {d : ℕ} (hd : D ^ 2 < d) : lambdaSquared (w s D) d = 0 := by
  unfold lambdaSquared
  refine sum_eq_zero fun d1 _ => sum_eq_zero fun d2 _ => ?_
  split_ifs with h
  · by_cases h1 : d1 ∈ T s D
    · by_cases h2 : d2 ∈ T s D
      · exfalso
        have hP := prodPrimes_ne_zero (s := s)
        have hd1 : 0 < d1 := Nat.pos_of_ne_zero (fun h0 => by
          have := mem_T_dvd s h1; rw [h0] at this; exact hP (Nat.eq_zero_of_zero_dvd this))
        have hd2 : 0 < d2 := Nat.pos_of_ne_zero (fun h0 => by
          have := mem_T_dvd s h2; rw [h0] at this; exact hP (Nat.eq_zero_of_zero_dvd this))
        have hle : d ≤ d1 * d2 := h ▸ Nat.le_of_dvd (Nat.mul_pos hd1 hd2) (Nat.lcm_dvd_mul d1 d2)
        have e1 : (d1 : ℝ) ≤ D := (mem_filter.mp h1).2
        have e2 : (d2 : ℝ) ≤ D := (mem_filter.mp h2).2
        have : (d : ℝ) ≤ d1 * d2 := by exact_mod_cast hle
        have : (d1 : ℝ) * d2 ≤ D * D :=
          mul_le_mul e1 e2 (Nat.cast_nonneg _)
            (by linarith [(Nat.one_le_cast.mpr hd1 : (1 : ℝ) ≤ d1)])
        nlinarith
      · rw [w_eq_zero s h2, mul_zero]
    · rw [w_eq_zero s h1, zero_mul]
  · rfl

/-- **The fundamental theorem of the Selberg sieve.** For any level `D ≥ 1`,
`∑_{(n, P) = 1} a_n ≤ X / S(D) + ∑_{d ∣ P, d ≤ D²} τ(d)² |R_d|`, where
`S(D) = ∑_{l ∣ P, l ≤ D} g(l)` and `g` is `selbergTerms`. -/
theorem siftedSum_le (hD : 1 ≤ D) :
    s.siftedSum ≤ s.totalMass / Ssum s D +
      ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
        (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (upperMoebius_lambdaSquared (w s D) (w_one s hD))
  rw [mainSum_eq s hD, mul_one_div] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [errSum, sum_filter]
  refine sum_le_sum fun d _ => ?_
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le s hD d) (abs_nonneg _)
  · rw [lambdaSquared_eq_zero s (not_le.mp hd), abs_zero, zero_mul]

end SelbergFundamental
