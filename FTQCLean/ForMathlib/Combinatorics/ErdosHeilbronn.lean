/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination

/-!
# The Erdős–Heilbronn problem

For `A, B ⊆ ℤ/p` the **restricted sumset** is `A ∔ B = {a + b : a ∈ A, b ∈ B, a ≠ b}`.

**Theorems.**

* `ErdosHeilbronn.card_le_card_restrictedSum` (Alon–Nathanson–Ruzsa). If `|A| ≠ |B|`, both are
  at least `2`, and `|A| + |B| ≤ p + 2`, then `|A ∔ B| ≥ |A| + |B| - 2`.
* `ErdosHeilbronn.card_restrictedSum_self` (Dias da Silva–Hamidoune; Erdős–Heilbronn
  conjecture). If `2 |A| ≤ p + 3`, then `|A ∔ A| ≥ 2 |A| - 3`.

**Proof** (the combinatorial Nullstellensatz). Suppose `C ⊇ A ∔ B` has `|C| ≤ m = |A| + |B| - 3`.
The polynomial `f = (x - y) ∏_{c ∈ C} (x + y - c) · (x + y)^{m - |C|}` vanishes on `A × B`, has
degree `m + 1`, and its coefficient of `x^{|A| - 1} y^{|B| - 1}` is that of
`(x - y)(x + y)^m`, namely `C(m, |A| - 2) - C(m, |A| - 1)`. From
`C(m, |A| - 1) (|A| - 1) = C(m, |A| - 2) (|B| - 1)` this vanishes mod `p` only if
`|A| = |B|` mod `p`, since `C(m, ·)` divides `m!` which is a unit for `m < p`.

## References

* N. Alon, M. B. Nathanson and I. Z. Ruzsa, *The polynomial method and restricted sums of
  congruence classes*, J. Number Theory 56 (1996).
* J. A. Dias da Silva and Y. O. Hamidoune, *Cyclic spaces for Grassmann derivatives and additive
  theory*, Bull. London Math. Soc. 26 (1994).
-/

open Finset MvPolynomial

namespace ErdosHeilbronn

variable {p : ℕ} [hp : Fact p.Prime]

/-- The restricted sumset `A ∔ B = {a + b : a ∈ A, b ∈ B, a ≠ b}`. -/
def restrictedSum (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  ((A ×ˢ B).filter fun x => x.1 ≠ x.2).image fun x => x.1 + x.2

theorem add_mem_restrictedSum {A B : Finset (ZMod p)} {a b : ZMod p} (ha : a ∈ A) (hb : b ∈ B)
    (hab : a ≠ b) : a + b ∈ restrictedSum A B :=
  mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩

theorem restrictedSum_mono {A B A' B' : Finset (ZMod p)} (hA : A ⊆ A') (hB : B ⊆ B') :
    restrictedSum A B ⊆ restrictedSum A' B' :=
  image_subset_image fun x hx => by
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hA hx.1.1, hB hx.1.2⟩, hx.2⟩

/-- A binomial coefficient `C(m, k)` with `m < p` is a unit mod `p`. -/
theorem choose_ne_zero {m k : ℕ} (hm : m < p) (hk : k ≤ m) : (m.choose k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have : p ∣ m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk, mul_assoc]
    exact dvd_mul_of_dvd_left h _
  exact absurd ((Nat.Prime.dvd_factorial hp.out).mp this) (not_le.mpr hm)

/-- The coefficient of `x^{a - 1} y^{b - 1}` in `(x - y)(x + y)^{a + b - 3}`. -/
theorem coeff_top {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((X 0 - X 1) * (X 0 + X 1) ^ (a + b - 3) : MvPolynomial (Fin 2) (ZMod p)).coeff
      (Finsupp.single 0 (a - 1) + Finsupp.single 1 (b - 1)) =
      (a + b - 3).choose (a - 2) - (a + b - 3).choose (a - 1) := by
  rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  have h0 : Finsupp.single (0 : Fin 2) (a - 1) + Finsupp.single 1 (b - 1) =
      Finsupp.single 0 1 + (Finsupp.single 0 (a - 2) + Finsupp.single 1 (b - 1)) := by
    rw [← add_assoc, ← Finsupp.single_add]; congr 2; omega
  have h1 : Finsupp.single (0 : Fin 2) (a - 1) + Finsupp.single 1 (b - 1) =
      Finsupp.single 1 1 + (Finsupp.single 0 (a - 1) + Finsupp.single 1 (b - 2)) := by
    rw [add_left_comm, ← Finsupp.single_add]; congr 2; omega
  congr 1
  · rw [h0, coeff_X_mul, coeff_add_pow]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      one_ne_zero, zero_ne_one, ↓reduceIte, add_zero,
      zero_add, mem_antidiagonal]
    split_ifs with h
    · rfl
    · exact absurd (by omega) h
  · rw [h1, coeff_X_mul, coeff_add_pow]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      one_ne_zero, zero_ne_one, ↓reduceIte, add_zero,
      zero_add, mem_antidiagonal]
    split_ifs with h
    · rfl
    · exact absurd (by omega) h

/-- `C(m, a - 2) ≠ C(m, a - 1)` mod `p` for `m = a + b - 3 < p` and `a ≠ b` mod `p`. -/
theorem choose_sub_ne_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : (a : ZMod p) ≠ b)
    (hp' : a + b - 3 < p) :
    ((a + b - 3).choose (a - 2) - (a + b - 3).choose (a - 1) : ZMod p) ≠ 0 := by
  have key := Nat.choose_succ_right_eq (a + b - 3) (a - 2)
  have e1 : a - 2 + 1 = a - 1 := by omega
  have e2 : a + b - 3 - (a - 2) = b - 1 := by omega
  rw [e1, e2] at key
  have key' : ((a + b - 3).choose (a - 1) : ZMod p) * ((a : ZMod p) - 1) =
      ((a + b - 3).choose (a - 2) : ZMod p) * ((b : ZMod p) - 1) := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) key
    simp only [Nat.cast_mul] at this
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
  intro h
  have hu := choose_ne_zero (p := p) (m := a + b - 3) (k := a - 2) hp' (by omega)
  have hw : ((a + b - 3).choose (a - 1) : ZMod p) = (a + b - 3).choose (a - 2) :=
    (sub_eq_zero.mp h).symm
  rw [hw] at key'
  have : ((a + b - 3).choose (a - 2) : ZMod p) * ((a : ZMod p) - b) = 0 := by
    linear_combination key'
  exact hab (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu))

theorem natCast_ne {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ≠ b) (hp' : a + b ≤ p + 2) :
    (a : ZMod p) ≠ b := by
  have h2 := hp.out.two_le
  intro h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rcases Nat.lt_or_ge a p with ha' | ha' <;> rcases Nat.lt_or_ge b p with hb' | hb'
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; exact hab h
  · obtain rfl : b = p := by omega
    rw [Nat.mod_self, Nat.mod_eq_of_lt ha'] at h; omega
  · obtain rfl : a = p := by omega
    rw [Nat.mod_self, Nat.mod_eq_of_lt hb'] at h; omega
  · omega

/-- **Alon–Nathanson–Ruzsa.** -/
theorem card_le_card_restrictedSum {A B : Finset (ZMod p)} (ha : 2 ≤ #A) (hb : 2 ≤ #B)
    (hab : #A ≠ #B) (hp' : #A + #B ≤ p + 2) : #A + #B - 2 ≤ #(restrictedSum A B) := by
  set a := #A with ha_def
  set b := #B with hb_def
  set C := restrictedSum A B
  set m := a + b - 3 with hm_def
  by_contra hlt
  push Not at hlt
  have hC : #C ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  set S : MvPolynomial (Fin 2) (ZMod p) := X 0 + X 1
  have hS : S.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have hD : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  -- the univariate factor `P(T) = ∏_{c ∈ C} (T - c) · T^{m - |C|}`
  set P : Polynomial (ZMod p) :=
    (∏ c ∈ C, (Polynomial.X - Polynomial.C c)) * Polynomial.X ^ (m - #C)
  have hPm : P.Monic := (Polynomial.monic_prod_of_monic _ _ fun c _ =>
    Polynomial.monic_X_sub_C c).mul (Polynomial.monic_X_pow _)
  have hPdeg : P.natDegree = m := by
    rw [Polynomial.natDegree_mul' (by
        rw [(Polynomial.monic_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C c).leadingCoeff,
          (Polynomial.monic_X_pow _).leadingCoeff]; simp),
      Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C c]
    simp only [Polynomial.natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one,
      Polynomial.natDegree_X_pow]
    omega
  set Q := P - Polynomial.X ^ m
  have hQcoeff : Q.coeff m = 0 := by
    have : P.coeff m = 1 := by rw [← hPdeg]; exact hPm
    simp [Q, this]
  have hQdeg : Q.natDegree < m + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (by
      rw [hPdeg, Polynomial.natDegree_X_pow, max_self]))
  have hR : (Polynomial.aeval S Q).totalDegree ≤ m - 1 := by
    rw [Polynomial.aeval_eq_sum_range' hQdeg]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    rw [mem_range] at hi
    by_cases hc : Q.coeff i = 0
    · simp [hc]
    have him : i < m := by
      rcases Nat.lt_or_ge i m with h | h
      · exact h
      · exact absurd (show i = m by omega ▸ hQcoeff) hc
    refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
    calc i * S.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hS
      _ ≤ m - 1 := by omega
  set f : MvPolynomial (Fin 2) (ZMod p) :=
    (X 0 - X 1) * ((∏ c ∈ C, (S - MvPolynomial.C c)) * S ^ (m - #C))
  have hf : f = (X 0 - X 1) * S ^ m + (X 0 - X 1) * Polynomial.aeval S Q := by
    have : Polynomial.aeval S P = (∏ c ∈ C, (S - MvPolynomial.C c)) * S ^ (m - #C) := by
      simp only [P, map_mul, map_prod, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    simp only [f, ← this, Q, map_sub, map_pow, Polynomial.aeval_X]
    ring
  set t : Fin 2 →₀ ℕ := Finsupp.single 0 (a - 1) + Finsupp.single 1 (b - 1)
  have htdeg : t.degree = m + 1 := by
    simp only [t, map_add, Finsupp.degree_single]; omega
  have hcoeff : f.coeff t ≠ 0 := by
    have hadd : ∀ x y : MvPolynomial (Fin 2) (ZMod p), (x + y).coeff t = x.coeff t + y.coeff t :=
      fun x y => by simp
    rw [hf, hadd, coeff_top ha hb, coeff_eq_zero_of_totalDegree_lt, add_zero]
    · exact choose_sub_ne_zero ha hb (natCast_ne ha hb hab hp') (by omega)
    · calc ((X 0 - X 1) * Polynomial.aeval S Q).totalDegree
          ≤ 1 + (m - 1) := (totalDegree_mul _ _).trans (add_le_add hD hR)
        _ < t.degree := by omega
  have htot : f.totalDegree = t.degree := by
    refine le_antisymm ?_ (le_totalDegree (mem_support_iff.mpr hcoeff))
    rw [hf, htdeg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow S m).trans (Nat.mul_le_mul_left m hS)
      omega
    · refine (totalDegree_mul _ _).trans ?_
      omega
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero f t hcoeff htot
    ![A, B] (by
      intro i; fin_cases i <;> simp [t] <;> omega)
  have hs0 : s 0 ∈ A := hs 0
  have hs1 : s 1 ∈ B := hs 1
  apply hne
  simp only [f, map_mul, map_sub, map_prod, map_pow, eval_X, eval_C, S, map_add]
  by_cases h01 : s 0 = s 1
  · simp [h01]
  · rw [Finset.prod_eq_zero (add_mem_restrictedSum hs0 hs1 h01) (sub_self _)]
    simp

/-- **Dias da Silva–Hamidoune** (the Erdős–Heilbronn conjecture). -/
theorem card_restrictedSum_self {A : Finset (ZMod p)} (hp' : 2 * #A ≤ p + 3) :
    2 * #A - 3 ≤ #(restrictedSum A A) := by
  rcases Nat.lt_or_ge #A 3 with h | h
  · rcases Nat.lt_or_ge #A 2 with h' | h'
    · omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
    have := Finset.card_pos.mpr ⟨_, add_mem_restrictedSum hx hy hxy⟩
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  have hB : #(A.erase x) = #A - 1 := Finset.card_erase_of_mem hx
  have := card_le_card_restrictedSum (A := A) (B := A.erase x) (by omega) (by omega) (by omega)
    (by omega)
  have hsub := Finset.card_le_card (restrictedSum_mono (subset_refl A) (Finset.erase_subset x A))
  omega

end ErdosHeilbronn
