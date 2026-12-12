/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensFirst
import FTQCLean.ForMathlib.FiniteField.MertensSecond
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Rankin's bound for smooth numbers

Let `Ψ(X, y)` be the number of integers `n ∈ [1, X]` all of whose prime factors are `≤ y`
(`RankinSmooth.Psi`). We prove

`Ψ(X, y) ≤ e²⁸ (log y)² X e^{-u/2}`,   `u = log X / log y`,   for `y ≥ 3`, `X ≥ 1`

(`RankinSmooth.psi_le_exp`), so smooth numbers are rare once `u → ∞` faster than `log log y`.

## Proof

* **Rankin's trick** (`psi_le`): for `σ ≥ 0`, `1 ≤ (X/n)^σ` gives
  `Ψ(X, y) ≤ X^σ ∑_{n y-smooth, n ≤ X} n^{-σ} ≤ X^σ ∏_{p ≤ y} ∑_{k ≤ X} p^{-σ k}`. The last step
  injects `n ↦ (v_p(n))_{p ≤ y}` into the product box (`rpow_factor`).
* Take `σ = 1 - 1/(2 log y)`. Each geometric factor is `≤ (1 - p^{-σ})⁻¹ ≤ exp (2 p^{-σ})`, and
  `p^{-σ} = p⁻¹ p^{1/(2 log y)} ≤ 1/p + (log p / p) / log y`.
* Mertens' theorems (`Mertens.abs_sum_inv_sub_log_log_le`, `Mertens.sum_log_div_le`) give
  `∑_{p ≤ y} p^{-σ} ≤ log log y + 14`.
-/

open Finset Real

namespace RankinSmooth

/-- `Ψ(X, y)`: the number of `y`-smooth integers in `[1, X]`. -/
def Psi (X y : ℕ) : ℕ := #{n ∈ Icc 1 X | ∀ p ∈ n.primeFactors, p ≤ y}

lemma rpow_factor (n y : ℕ) (hn : n ≠ 0) (hs : ∀ p ∈ n.primeFactors, p ≤ y) (σ : ℝ) :
    (n : ℝ) ^ (-σ) = ∏ p ∈ Nat.primesLE y, ((p : ℝ) ^ (-σ)) ^ (n.factorization p) := by
  have hsub : n.factorization.support ⊆ Nat.primesLE y := by
    intro p hp
    rw [Nat.support_factorization] at hp
    rw [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨by have := hs p hp; omega, Nat.prime_of_mem_primeFactors hp⟩
  have h1 : (n : ℝ) = ∏ p ∈ Nat.primesLE y, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
    push_cast; rfl
  rw [h1, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  refine prod_congr rfl fun p _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), mul_comm]

/-- **Rankin's trick**: for `σ ≥ 0`, `Ψ(X, y) ≤ X^σ ∏_{p ≤ y} ∑_{k ≤ X} p^{-σ k}`. -/
theorem psi_le (X y : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (Psi X y : ℝ) ≤ (X : ℝ) ^ σ *
      ∏ p ∈ Nat.primesLE y, ∑ k ∈ range (X + 1), ((p : ℝ) ^ (-σ)) ^ k := by
  classical
  set S := {n ∈ Icc 1 X | ∀ p ∈ n.primeFactors, p ≤ y}
  set ι := {p // p ∈ Nat.primesLE y}
  set F : (ι → ℕ) → ℝ := fun v => ∏ i : ι, ((i.1 : ℝ) ^ (-σ)) ^ (v i)
  set φ : ℕ → (ι → ℕ) := fun n i => n.factorization i.1
  have hF0 : ∀ v, 0 ≤ F v := fun v => prod_nonneg fun _ _ => by positivity
  have hval : ∀ n ∈ S, (n : ℝ) ^ (-σ) = F (φ n) := by
    intro n hn
    simp only [S, mem_filter, mem_Icc] at hn
    rw [rpow_factor n y (by omega) hn.2]
    simp only [F, φ]
    exact (prod_coe_sort (Nat.primesLE y) fun p => ((p : ℝ) ^ (-σ)) ^ (n.factorization p)).symm
  have hinj : Set.InjOn φ S := by
    intro n hn m hm h
    simp only [S, coe_filter, Set.mem_ofPred_eq, mem_Icc] at hn hm
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p => ?_
    by_cases hp : p ∈ Nat.primesLE y
    · exact congrFun h ⟨p, hp⟩
    · have hn' : p ∉ n.primeFactors := fun h' => hp (by
        rw [Nat.primesLE, Nat.mem_primesBelow]
        exact ⟨by have := hn.2 p h'; omega, Nat.prime_of_mem_primeFactors h'⟩)
      have hm' : p ∉ m.primeFactors := fun h' => hp (by
        rw [Nat.primesLE, Nat.mem_primesBelow]
        exact ⟨by have := hm.2 p h'; omega, Nat.prime_of_mem_primeFactors h'⟩)
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hn' hm'
      rw [hn', hm']
  have himg : S.image φ ⊆ Fintype.piFinset (fun _ : ι => range (X + 1)) := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    simp only [S, mem_filter, mem_Icc] at hn
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have := Nat.factorization_lt i.1 (show n ≠ 0 by omega)
    simp only [φ]; omega
  have hcard : (Psi X y : ℝ) ≤ ∑ n ∈ S, (X : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
    have : (Psi X y : ℝ) = ∑ n ∈ S, (1 : ℝ) := by simp [Psi, S]
    rw [this]
    refine sum_le_sum fun n hn => ?_
    simp only [S, mem_filter, mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hn0.le (by exact_mod_cast hn.1.2) hσ
  calc (Psi X y : ℝ) ≤ ∑ n ∈ S, (X : ℝ) ^ σ * (n : ℝ) ^ (-σ) := hcard
    _ = (X : ℝ) ^ σ * ∑ n ∈ S, F (φ n) := by
        rw [← mul_sum]; congr 1; exact sum_congr rfl hval
    _ = (X : ℝ) ^ σ * ∑ v ∈ S.image φ, F v := by rw [sum_image hinj]
    _ ≤ (X : ℝ) ^ σ * ∑ v ∈ Fintype.piFinset (fun _ : ι => range (X + 1)), F v := by
        gcongr
    _ = (X : ℝ) ^ σ * ∏ p ∈ Nat.primesLE y, ∑ k ∈ range (X + 1), ((p : ℝ) ^ (-σ)) ^ k := by
        congr 1
        rw [← prod_coe_sort (Nat.primesLE y), prod_univ_sum]


lemma geom_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) (m : ℕ) :
    ∑ k ∈ range m, a ^ k ≤ 1 / (1 - a) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) h0 h1
  rw [range_eq_Ico]; rw [pow_zero] at this; exact this

lemma inv_one_sub_le_exp {a : ℝ} (h0 : 0 ≤ a) (h : a ^ 2 ≤ 1 / 2) :
    1 / (1 - a) ≤ exp (2 * a) := by
  have ha : a < 1 := by nlinarith
  have hq := quadratic_le_exp_of_nonneg (x := 2 * a) (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ 1 - a)
  nlinarith

lemma exp_le_one_add_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : exp t ≤ 1 + 2 * t := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp
  have := exp_bound_div_one_sub_of_interval' ht (by linarith)
  refine this.le.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Rankin's bound for smooth numbers**: for `y ≥ 3` and `X ≥ 1`,
`Ψ(X, y) ≤ e²⁸ (log y)² X exp (-u / 2)` with `u = log X / log y`. -/
theorem psi_le_exp (X y : ℕ) (hX : 1 ≤ X) (hy : 3 ≤ y) :
    (Psi X y : ℝ) ≤ exp 28 * log y ^ 2 * X * exp (-(log X / (2 * log y))) := by
  have hy3 : (3 : ℝ) ≤ y := by exact_mod_cast hy
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hLy : 1 ≤ log (y : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  set Ly := log (y : ℝ)
  set δ := 1 / (2 * Ly)
  have hδ0 : 0 < δ := by positivity
  have hδ : δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set σ := 1 - δ
  have hσ : 0 ≤ σ := by linarith
  set P := Nat.primesLE y
  have hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ y := by
    intro p hp
    have hp' : p ∈ Nat.primesLE y := hp
    rw [Nat.primesLE, Nat.mem_primesBelow] at hp'
    exact ⟨hp'.2.two_le, by omega⟩
  -- the bound on each `a_p = p^{-σ}`
  have ha0 : ∀ p ∈ P, 0 ≤ (p : ℝ) ^ (-σ) := fun p _ => by positivity
  have ha1 : ∀ p ∈ P, (p : ℝ) ^ (-σ) < 1 := by
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (hP p hp).1
    exact Real.rpow_lt_one_of_one_lt_of_neg this (by linarith)
  have ha2 : ∀ p ∈ P, ((p : ℝ) ^ (-σ)) ^ 2 ≤ 1 / 2 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (p : ℝ) ^ (-σ * ((2 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := by gcongr
  have ha3 : ∀ p ∈ P, (p : ℝ) ^ (-σ) ≤ 1 / p + 1 / Ly * (log p / p) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1
    have hpy : (p : ℝ) ≤ y := by exact_mod_cast (hP p hp).2
    have hp0 : (0 : ℝ) < p := by linarith
    have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
    have hlpy : log (p : ℝ) ≤ Ly := log_le_log hp0 hpy
    have e1 : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-1 : ℝ) * exp (log p * δ) := by
      rw [← Real.rpow_def_of_pos hp0, ← Real.rpow_add hp0]; congr 1; simp only [σ]; ring
    have e2 : exp (log p * δ) ≤ 1 + 2 * (log p * δ) := by
      refine exp_le_one_add_two_mul (by positivity) ?_
      calc log (p : ℝ) * δ ≤ Ly * δ := by gcongr
        _ = 1 / 2 := by simp only [δ]; field_simp
    rw [e1, Real.rpow_neg_one]
    calc (p : ℝ)⁻¹ * exp (log p * δ) ≤ (p : ℝ)⁻¹ * (1 + 2 * (log p * δ)) := by gcongr
      _ = 1 / p + 1 / Ly * (log p / p) := by simp only [δ]; field_simp
  have hsum : ∑ p ∈ P, (p : ℝ) ^ (-σ) ≤ log Ly + 14 := by
    have m2 := Mertens.abs_sum_inv_sub_log_log_le y (by omega)
    have m1 := Mertens.sum_log_div_le y (by omega)
    have hl4 : log (4 : ℝ) < 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
    calc ∑ p ∈ P, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ P, (1 / (p : ℝ) + 1 / Ly * (log p / p)) :=
          sum_le_sum ha3
      _ = ∑ p ∈ P, 1 / (p : ℝ) + 1 / Ly * ∑ p ∈ P, log p / p := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ (log Ly + 11) + 1 / Ly * (Ly + log 4) := by
          gcongr
          linarith [(abs_le.mp m2).2]
      _ ≤ log Ly + 14 := by
          have : 1 / Ly * (Ly + log 4) = 1 + log 4 / Ly := by field_simp
          rw [this]
          have : log 4 / Ly ≤ log 4 := div_le_self (by positivity) hLy
          linarith
  have hprod : ∏ p ∈ P, ∑ k ∈ range (X + 1), ((p : ℝ) ^ (-σ)) ^ k ≤ exp 28 * Ly ^ 2 := by
    calc ∏ p ∈ P, ∑ k ∈ range (X + 1), ((p : ℝ) ^ (-σ)) ^ k
        ≤ ∏ p ∈ P, exp (2 * (p : ℝ) ^ (-σ)) := by
          refine prod_le_prod₀ (fun p hp => sum_nonneg fun k _ => pow_nonneg (ha0 p hp) _)
            fun p hp => ?_
          exact (geom_le (ha0 p hp) (ha1 p hp) _).trans (inv_one_sub_le_exp (ha0 p hp) (ha2 p hp))
      _ = exp (2 * ∑ p ∈ P, (p : ℝ) ^ (-σ)) := by rw [← exp_sum, mul_sum]
      _ ≤ exp (2 * (log Ly + 14)) := by gcongr
      _ = exp 28 * Ly ^ 2 := by
          rw [show 2 * (log Ly + 14) = 28 + 2 * log Ly by ring, exp_add,
            show 2 * log Ly = log (Ly ^ 2) by rw [Real.log_pow]; push_cast; ring,
            exp_log (by positivity)]
  have hXσ : (X : ℝ) ^ σ = X * exp (-(log X / (2 * Ly))) := by
    rw [Real.rpow_def_of_pos hX0, show log (X : ℝ) * σ = log X + -(log X / (2 * Ly)) by
      simp only [σ, δ]; ring, exp_add, exp_log hX0]
  calc (Psi X y : ℝ) ≤ (X : ℝ) ^ σ *
        ∏ p ∈ P, ∑ k ∈ range (X + 1), ((p : ℝ) ^ (-σ)) ^ k := psi_le X y hσ
    _ ≤ (X : ℝ) ^ σ * (exp 28 * Ly ^ 2) := by gcongr
    _ = exp 28 * Ly ^ 2 * X * exp (-(log X / (2 * Ly))) := by rw [hXσ]; ring

end RankinSmooth
