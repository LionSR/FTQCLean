/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.LargeSieve
import Mathlib.Algebra.Order.Chebyshev

/-!
# The arithmetic large sieve (prime moduli)

If `A ⊆ [0, N)` avoids, for each prime `p ≤ Q`, a set `Ω_p` of `ω(p) < p` residue classes, then

`|A| · ∑_{p ≤ Q} ω(p) / (p - ω(p)) ≤ N + Q² (1 + 2 log Q)`.

The analytic input is the large sieve inequality for Farey fractions
(`LargeSieve.large_sieve_farey`) applied to `a_n = 1_A(n)`. The arithmetic input (Rényi) is the
lower bound `∑_{0 < a < p} |S(a/p)|² ≥ |A|² ω(p) / (p - ω(p))` for `S(x) = ∑_{n ∈ A} e(nx)`:
by orthogonality of additive characters, `∑_{a < p} |S(a/p)|² = p ∑_h Z(h)²`, where `Z(h)` counts
the elements of `A` in the class `h`; these are supported on `p - ω(p)` classes, so
Cauchy–Schwarz gives `∑_h Z(h)² ≥ |A|² / (p - ω(p))`, and the `a = 0` term is `|A|²`.

## Main results

* `ArithmeticLargeSieve.sum_e_div`: orthogonality `∑_{a < p} e(ak/p) = p · [p ∣ k]`.
* `ArithmeticLargeSieve.sum_norm_sq_S`: Parseval for residues mod `p`.
* `ArithmeticLargeSieve.lower_bound`: Rényi's lower bound.
* `ArithmeticLargeSieve.card_mul_le`: the arithmetic large sieve.
-/

open Finset Complex ComplexConjugate

namespace ArithmeticLargeSieve

open LargeSieve

lemma e_eq_one_iff (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hπ : (2 * Real.pi : ℂ) * I ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((x : ℝ) : ℂ) = n := by
      have h2 : ((x : ℂ)) * (2 * Real.pi * I) = (n : ℂ) * (2 * Real.pi * I) := by
        rw [← hn]; push_cast; ring
      exact mul_right_cancel₀ (by simp [mul_assoc, Real.pi_ne_zero, I_ne_zero]) h2
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- Orthogonality: `∑_{a < p} e(a k / p) = p` if `p ∣ k` and `0` otherwise. -/
lemma sum_e_div (p : ℕ) (hp : 0 < p) (k : ℤ) :
    ∑ a ∈ range p, e (a * (k / p)) = if (p : ℤ) ∣ k then (p : ℂ) else 0 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [e_nsmul]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have : e ((p : ℝ) * m / p) = 1 := by
      rw [mul_div_cancel_left₀ _ hp', e_eq_one_iff]; exact ⟨m, rfl⟩
    simp only [Int.cast_mul, Int.cast_natCast, this, one_pow, sum_const, card_range,
      nsmul_eq_mul, mul_one]
  · have hne : e ((k : ℝ) / p) ≠ 1 := by
      rw [Ne, e_eq_one_iff]
      rintro ⟨n, hn⟩
      apply h
      refine ⟨n, ?_⟩
      have : (k : ℝ) = p * n := by rw [div_eq_iff hp'] at hn; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne, ← e_nsmul]
    have : e ((p : ℝ) * (k / p)) = 1 := by
      rw [mul_div_cancel₀ _ hp', e_eq_one_iff]; exact ⟨k, rfl⟩
    rw [this, sub_self, zero_div]

variable (A : Finset ℕ)

/-- The exponential sum `S(x) = ∑_{n ∈ A} e(n x)`. -/
noncomputable def S (x : ℝ) : ℂ := ∑ n ∈ A, e (n * x)

/-- The number of elements of `A` in the residue class `h` mod `p`. -/
def Z (p h : ℕ) : ℕ := #{n ∈ A | n % p = h}

lemma card_pairs_eq (p : ℕ) (hp : 0 < p) :
    #{x ∈ A ×ˢ A | x.1 % p = x.2 % p} = ∑ h ∈ range p, Z A p h ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.1 % p) (t := range p)]
  · refine sum_congr rfl fun h _ => ?_
    rw [sq, Z, ← card_product]
    congr 1
    ext x
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, by omega⟩
    · rintro ⟨⟨h1, h4⟩, h2, h5⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩
  · intro x _
    exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hp))

lemma sum_e_div_nat (p : ℕ) (hp : 0 < p) (n m : ℕ) :
    ∑ a ∈ range p, e (a * (((n : ℝ) - m) / p)) = if n % p = m % p then (p : ℂ) else 0 := by
  have h := sum_e_div p hp ((n : ℤ) - m)
  push_cast at h
  rw [h]
  have : (p : ℤ) ∣ (n : ℤ) - m ↔ n % p = m % p := by
    rw [← Nat.modEq_iff_dvd]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [this]

/-- **Parseval** for residues mod `p`: `∑_{a < p} |S(a/p)|² = p ∑_h Z(h)²`. -/
lemma sum_norm_sq_S (p : ℕ) (hp : 0 < p) :
    ∑ a ∈ range p, ‖S A (a / p)‖ ^ 2 = p * ∑ h ∈ range p, (Z A p h : ℝ) ^ 2 := by
  have hc : ((∑ a ∈ range p, ‖S A (a / p)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ A, ∑ m ∈ A, ∑ a ∈ range p, e (a * (((n : ℝ) - m) / p)) := by
    push_cast
    calc ∑ a ∈ range p, ((‖S A (a / p)‖ : ℂ)) ^ 2
        = ∑ a ∈ range p, ∑ n ∈ A, ∑ m ∈ A, e (a * (((n : ℝ) - m) / p)) := by
          refine sum_congr rfl fun a _ => ?_
          rw [← Complex.mul_conj', S, map_sum, sum_mul_sum]
          refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
          rw [← e_neg, ← e_add]
          congr 1
          ring
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun n _ => sum_comm
  have hc2 : ∑ n ∈ A, ∑ m ∈ A, ∑ a ∈ range p, e (a * (((n : ℝ) - m) / p)) =
      (p : ℂ) * (#{x ∈ A ×ˢ A | x.1 % p = x.2 % p} : ℕ) := by
    simp only [sum_e_div_nat p hp]
    rw [card_filter, sum_product]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  rw [hc2, card_pairs_eq A p hp] at hc
  have hc' : ((∑ a ∈ range p, ‖S A (a / p)‖ ^ 2 : ℝ) : ℂ) =
      ((p * ∑ h ∈ range p, (Z A p h : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [hc]; push_cast; rfl
  exact_mod_cast hc'

lemma S_zero : S A 0 = #A := by
  simp [S, e_zero]

lemma sum_Z (p : ℕ) (hp : 0 < p) : ∑ h ∈ range p, Z A p h = #A := by
  rw [card_eq_sum_card_fiberwise (f := fun n => n % p) (t := range p)]
  · rfl
  · intro n _
    exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ hp))

/-- If `A` avoids the residue classes `Ω` modulo `p`, then
`∑_{0 < a < p} |S(a/p)|² ≥ |A|² · #Ω / (p - #Ω)`. -/
lemma lower_bound (p : ℕ) (hp : 0 < p) (Ω : Finset ℕ) (hΩ : Ω ⊆ range p) (hlt : #Ω < p)
    (hA : ∀ n ∈ A, n % p ∉ Ω) :
    (#A : ℝ) ^ 2 * (#Ω / ((p : ℝ) - #Ω)) ≤ ∑ a ∈ Ico 1 p, ‖S A (a / p)‖ ^ 2 := by
  have hfull := sum_norm_sq_S A p hp
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp] at hfull
  simp only [Nat.cast_zero, zero_div, S_zero, Complex.norm_natCast, zero_add] at hfull
  rw [← range_eq_Ico] at hfull
  have hsupp : ∀ h ∈ Ω, Z A p h = 0 := by
    intro h hh
    rw [Z, card_eq_zero, filter_eq_empty_iff]
    intro n hn h'
    exact hA n hn (h' ▸ hh)
  have hsumZ : (#A : ℝ) = ∑ h ∈ range p \ Ω, (Z A p h : ℝ) := by
    have hz : ∑ h ∈ Ω, (Z A p h : ℝ) = 0 :=
      sum_eq_zero fun h hh => by rw [hsupp h hh, Nat.cast_zero]
    rw [← sum_Z A p hp, ← sum_sdiff hΩ]
    push_cast
    rw [hz, add_zero]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range p \ Ω) (f := fun h => (Z A p h : ℝ))
  rw [← hsumZ, card_sdiff_of_subset hΩ, card_range] at hcs
  have hsq : ∑ h ∈ range p \ Ω, (Z A p h : ℝ) ^ 2 ≤ ∑ h ∈ range p, (Z A p h : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
  have hpo : (0 : ℝ) < (p : ℝ) - #Ω := by
    have : ((#Ω : ℕ) : ℝ) < p := by exact_mod_cast hlt
    linarith
  have hcast : ((p - #Ω : ℕ) : ℝ) = (p : ℝ) - #Ω := by rw [Nat.cast_sub hlt.le]
  rw [hcast] at hcs
  -- `∑_{0<a<p} = p ∑ Z² - |A|²`
  have hrest : ∑ a ∈ Ico 1 p, ‖S A (a / p)‖ ^ 2 =
      p * ∑ h ∈ range p, (Z A p h : ℝ) ^ 2 - (#A : ℝ) ^ 2 := by
    linarith
  rw [hrest]
  have key : (#A : ℝ) ^ 2 ≤ ((p : ℝ) - #Ω) * ∑ h ∈ range p, (Z A p h : ℝ) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hsq hpo.le)
  have e1 : (#A : ℝ) ^ 2 * (#Ω / ((p : ℝ) - #Ω)) =
      (#A : ℝ) ^ 2 * p / ((p : ℝ) - #Ω) - (#A : ℝ) ^ 2 := by
    field_simp; ring
  rw [e1]
  have : (#A : ℝ) ^ 2 * p / ((p : ℝ) - #Ω) ≤ p * ∑ h ∈ range p, (Z A p h : ℝ) ^ 2 := by
    rw [div_le_iff₀ hpo]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  linarith

/-- The Farey points `a/p` with `p ≤ Q` prime and `0 < a < p`. -/
def primePoints (Q : ℕ) : Finset (ℕ × ℕ) :=
  ({p ∈ Icc 1 Q | p.Prime}).biUnion fun p => (Ico 1 p).image fun a => (a, p)

lemma primePoints_subset (Q : ℕ) : primePoints Q ⊆ farey Q := by
  intro r hr
  simp only [primePoints, mem_biUnion, mem_filter, mem_Icc, mem_image, mem_Ico] at hr
  obtain ⟨p, ⟨⟨hp1, hpQ⟩, hp⟩, a, ⟨ha1, hap⟩, rfl⟩ := hr
  simp only [farey, mem_filter, mem_product, mem_range, mem_Icc]
  refine ⟨⟨by omega, hp1, hpQ⟩, hap, ?_⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun h => by have := Nat.le_of_dvd (by omega) h; omega))

lemma sum_primePoints (Q : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ r ∈ primePoints Q, f r = ∑ p ∈ Icc 1 Q with p.Prime, ∑ a ∈ Ico 1 p, f (a, p) := by
  rw [primePoints, sum_biUnion]
  · refine sum_congr rfl fun p _ => ?_
    rw [sum_image]
    intro a _ b _ h
    exact (Prod.mk.inj h).1
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro r hr hr'
    simp only [mem_image] at hr hr'
    obtain ⟨a, _, rfl⟩ := hr
    obtain ⟨b, _, h⟩ := hr'
    exact hne (Prod.mk.inj h).2.symm

/-- **Arithmetic large sieve** (prime moduli): if `A ⊆ [0, N)` avoids, for every prime `p ≤ Q`,
a set `Ω_p` of `ω(p) < p` residue classes mod `p`, then
`|A| · ∑_{p ≤ Q} ω(p) / (p - ω(p)) ≤ N + Q² (1 + 2 log Q)`. -/
theorem card_mul_le (N Q : ℕ) (hQ : 1 ≤ Q) (hAN : A ⊆ range N) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p, p.Prime → p ≤ Q → Ω p ⊆ range p) (hlt : ∀ p, p.Prime → p ≤ Q → #(Ω p) < p)
    (hA : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ A, n % p ∉ Ω p) :
    (#A : ℝ) * ∑ p ∈ Icc 1 Q with p.Prime, (#(Ω p) : ℝ) / ((p : ℝ) - #(Ω p)) ≤
      N + (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q) := by
  set L := ∑ p ∈ Icc 1 Q with p.Prime, (#(Ω p) : ℝ) / ((p : ℝ) - #(Ω p))
  set Δ := (N : ℝ) + (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)
  have hΔ : 0 ≤ Δ := by
    have : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    positivity
  set a : ℕ → ℂ := fun n => if n ∈ A then 1 else 0 with ha
  have hSa : ∀ x : ℝ, ∑ n ∈ range N, a n * e (n * x) = S A x := by
    intro x
    simp only [ha, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, S]
    congr 1
    ext n
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨mem_range.mp (hAN h), h⟩⟩
  have hna : ∑ n ∈ range N, ‖a n‖ ^ 2 = #A := by
    have h1 : ∑ n ∈ range N, ‖a n‖ ^ 2 = ∑ n ∈ range N, (if n ∈ A then (1 : ℝ) else 0) :=
      sum_congr rfl fun n _ => by simp only [ha]; split_ifs <;> simp
    rw [h1, sum_boole]
    congr 2
    ext n
    simp only [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨mem_range.mp (hAN h), h⟩⟩
  have hls := large_sieve_farey Q hQ a N
  simp only [hSa, hna] at hls
  have hsub : ∑ r ∈ primePoints Q, ‖S A (fval r)‖ ^ 2 ≤ ∑ r ∈ farey Q, ‖S A (fval r)‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (primePoints_subset Q) (fun _ _ _ => by positivity)
  rw [sum_primePoints] at hsub
  have hlow : (#A : ℝ) ^ 2 * L ≤
      ∑ p ∈ Icc 1 Q with p.Prime, ∑ a ∈ Ico 1 p, ‖S A (fval (a, p))‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mem_filter, mem_Icc] at hp
    exact lower_bound A p hp.2.pos (Ω p) (hΩ p hp.2 hp.1.2) (hlt p hp.2 hp.1.2)
      (hA p hp.2 hp.1.2)
  have htot : (#A : ℝ) ^ 2 * L ≤ Δ * #A := (hlow.trans hsub).trans hls
  rcases Nat.eq_zero_or_pos #A with h0 | h0
  · rw [h0, Nat.cast_zero, zero_mul]; exact hΔ
  · have hA0 : (0 : ℝ) < #A := by exact_mod_cast h0
    have : (#A : ℝ) * ((#A : ℝ) * L) ≤ (#A : ℝ) * Δ := by nlinarith
    have := le_of_mul_le_mul_left this hA0
    linarith

end ArithmeticLargeSieve
