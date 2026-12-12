/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.HardyRamanujan
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Field.GeomSum


/-!
# Erdős' multiplication table theorem

The number of distinct entries `a b` (`1 ≤ a, b ≤ N`) of the `N × N` multiplication table is
`o(N²)`; quantitatively it is at most `3400 N² / log log N` once `log log N ≥ 6`.

Proof (Erdős): by the Hardy–Ramanujan theorem (Turán's variance bound) almost all `a ≤ N` have
`ω(a) ≈ L = log log N`. For two such `a, b`, the product `m = a b` has
`Ω(m) = Ω(a) + Ω(b) ≥ ω(a) + ω(b) ≈ 2L`. Since `∑_{m ≤ M} (Ω(m) - ω(m)) ≤ M`
(`sum_Ω_sub_ω_le`), almost all `m ≤ N²` have `Ω(m) - ω(m)` small, so `ω(m) ≈ 2L`, far from
`log log N² = L + log 2`. Hardy–Ramanujan at `N²` bounds the number of such `m`.

## Main results

* `MultiplicationTable.sum_Ω_sub_ω_le`: `∑_{m ≤ M} (Ω(m) - ω(m)) ≤ M`.
* `MultiplicationTable.card_table_le`: `|{a b : a, b ≤ N}| ≤ 3400 N² / log log N`.
* `MultiplicationTable.tendsto_card_table_div`: `|{a b : a, b ≤ N}| / N² → 0`.
-/

open Finset Real Nat Filter Topology

namespace MultiplicationTable

open HardyRamanujan (ω)

/-- `Ω(n)`, the number of prime factors counted with multiplicity. -/
def Ω (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p

lemma Ω_eq (n : ℕ) : Ω n = ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, Ω]

lemma Ω_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : Ω (a * b) = Ω a + Ω b := by
  rw [Ω_eq, Ω_eq, Ω_eq, ArithmeticFunction.cardFactors_mul ha hb]

lemma ω_le_Ω (n : ℕ) : ω n ≤ Ω n := by
  rw [HardyRamanujan.ω, card_eq_sum_ones, Ω]
  refine sum_le_sum fun p hp => ?_
  have := Nat.prime_of_mem_primeFactors hp
  exact (this.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp))

/-- `Ω(m) - ω(m) = ∑_{p ≤ M} #{2 ≤ k ≤ M : p^k ∣ m}` for `0 < m ≤ M`. -/
lemma Ω_sub_ω {M m : ℕ} (hm : m ∈ Ioc 0 M) :
    Ω m - ω m = ∑ p ∈ primesLE M, #{k ∈ Icc 2 M | p ^ k ∣ m} := by
  rw [mem_Ioc] at hm
  have hm0 : m ≠ 0 := by omega
  have e1 : Ω m - ω m = ∑ p ∈ m.primeFactors, (m.factorization p - 1) := by
    rw [Ω, HardyRamanujan.ω, card_eq_sum_ones]
    rw [eq_comm]
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm0
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [e1]
  have hsub : m.primeFactors ⊆ primesLE M := by
    intro p hp
    rw [mem_primesLE]
    exact ⟨le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hm.2,
      Nat.prime_of_mem_primeFactors hp⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hfilt : {k ∈ Icc 2 M | p ^ k ∣ m} = Icc 2 (m.factorization p) := by
      ext k
      simp only [mem_filter, mem_Icc]
      rw [hp'.pow_dvd_iff_le_factorization hm0]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, le_trans h2 ?_⟩, h2⟩
        have h3 : m.factorization p < p ^ m.factorization p :=
          Nat.lt_pow_self hp'.one_lt
        have h4 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
        omega
    rw [hfilt, Nat.card_Icc]; omega
  · intro p _ hp
    rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro k hk hdvd
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have : p ∣ m := (dvd_pow_self p (by omega)).trans hdvd
    have hpp : p.Prime := (mem_primesLE.mp (by assumption)).2
    exact hp (Nat.mem_primeFactors.mpr ⟨hpp, this, hm0⟩)

lemma sum_Icc_inv_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Icc 2 M, (1 : ℝ) / (n * (n - 1)) ≤ 1 - 1 / M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    push_cast
    have hMne : (M : ℝ) ≠ 0 := by positivity
    have e : (1 : ℝ) / ((M + 1) * (M + 1 - 1)) = 1 / M - 1 / (M + 1) := by
      rw [show (M : ℝ) + 1 - 1 = M by ring]
      field_simp; ring
    rw [e]; linarith

lemma geom_le {p : ℕ} (hp : 2 ≤ p) (M : ℕ) :
    ∑ k ∈ Icc 2 M, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / (p * (p - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hx1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := geom_sum_Ico_le_of_lt_one (m := 2) (n := M + 1) hx0 hx1
  have e : Icc 2 M = Ico 2 (M + 1) := by ext; simp
  rw [e]
  simp only [one_div_pow] at h ⊢
  refine h.trans (le_of_eq ?_)
  field_simp

/-- `∑_{m ≤ M} (Ω(m) - ω(m)) ≤ M`. -/
theorem sum_Ω_sub_ω_le (M : ℕ) :
    ∑ m ∈ Ioc 0 M, ((Ω m : ℝ) - ω m) ≤ M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h1 : ∀ m ∈ Ioc 0 M, ((Ω m : ℝ) - ω m) =
      ∑ p ∈ primesLE M, ∑ k ∈ Icc 2 M, if p ^ k ∣ m then (1 : ℝ) else 0 := by
    intro m hm
    rw [← Nat.cast_sub (ω_le_Ω m), Ω_sub_ω hm]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [sum_boole]
  rw [sum_congr rfl h1, sum_comm]
  calc ∑ p ∈ primesLE M, ∑ m ∈ Ioc 0 M, ∑ k ∈ Icc 2 M, (if p ^ k ∣ m then (1 : ℝ) else 0)
      = ∑ p ∈ primesLE M, ∑ k ∈ Icc 2 M, ((M / p ^ k : ℕ) : ℝ) := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_boole, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ p ∈ primesLE M, ∑ k ∈ Icc 2 M, (M : ℝ) * (1 / (p : ℝ) ^ k) := by
        refine sum_le_sum fun p _ => sum_le_sum fun k _ => ?_
        rw [mul_one_div]
        have := Nat.cast_div_le (α := ℝ) (m := M) (n := p ^ k)
        push_cast at this
        exact this
    _ ≤ ∑ p ∈ primesLE M, (M : ℝ) * (1 / (p * (p - 1))) := by
        refine sum_le_sum fun p hp => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (geom_le (mem_primesLE.mp hp).2.two_le M) (Nat.cast_nonneg _)
    _ ≤ ∑ n ∈ Icc 2 M, (M : ℝ) * (1 / (n * (n - 1))) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun n hn _ => ?_
        · intro p hp
          rw [mem_primesLE] at hp
          exact mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
        · have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
          have : (0 : ℝ) ≤ n * (n - 1) := by nlinarith
          positivity
    _ ≤ M := by
        rw [← mul_sum]
        have := sum_Icc_inv_le M hM
        have h0 : (0 : ℝ) ≤ 1 / M := by positivity
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        nlinarith

/-- The `N × N` multiplication table: the set of products `a b` with `1 ≤ a, b ≤ N`. -/
def table (N : ℕ) : Finset ℕ := image (fun p : ℕ × ℕ => p.1 * p.2) (Ioc 0 N ×ˢ Ioc 0 N)

lemma loglog_sq {N : ℕ} (hN : 2 ≤ N) :
    Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)) = Real.log 2 + Real.log (Real.log N) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  push_cast
  rw [Real.log_pow, Real.log_mul (by norm_num) (Real.log_pos hN1).ne']
  norm_num

/-- **Erdős' multiplication table theorem** (quantitative form): if `log log N ≥ 6`, the
`N × N` multiplication table has at most `3400 N² / log log N` distinct entries. -/
theorem card_table_le (N : ℕ) (hN : 3 ≤ N) (hL : 6 ≤ Real.log (Real.log N)) :
    (#(table N) : ℝ) ≤ 3400 * N ^ 2 / Real.log (Real.log N) := by
  set L := Real.log (Real.log N) with hL_def
  have hL0 : 0 < L := by linarith
  set t := L / 8 with ht_def
  have ht : 0 < t := by positivity
  have hlog2 := Real.log_two_lt_d9
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set Bad := {a ∈ Ioc 0 N | t ≤ |(ω a : ℝ) - L|} with hBad_def
  set E1 := {m ∈ Ioc 0 (N ^ 2) | t ≤ (Ω m : ℝ) - ω m} with hE1_def
  set L₂ := Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)) with hL₂_def
  have hL₂ : L₂ = Real.log 2 + L := loglog_sq (by omega)
  set E2 := {m ∈ Ioc 0 (N ^ 2) | L / 2 ≤ |(ω m : ℝ) - L₂|} with hE2_def
  -- the three estimates
  have hBad : (#Bad : ℝ) * L ≤ 1600 * N := by
    have h := HardyRamanujan.card_far_mul_sq_le N hN ht
    rw [← hL_def, ← hBad_def] at h
    have h2 : (#Bad : ℝ) * L * L ≤ 1600 * N * L := by
      have : (3 * L + 132) ≤ 25 * L := by linarith
      have := mul_le_mul_of_nonneg_left this hN0
      rw [ht_def] at h
      nlinarith
    exact le_of_mul_le_mul_right h2 hL0
  have hE1 : (#E1 : ℝ) * L ≤ 8 * N ^ 2 := by
    have hs := sum_Ω_sub_ω_le (N ^ 2)
    have hge : (#E1 : ℝ) * t ≤ ∑ m ∈ Ioc 0 (N ^ 2), ((Ω m : ℝ) - ω m) := by
      calc (#E1 : ℝ) * t = ∑ m ∈ E1, t := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ E1, ((Ω m : ℝ) - ω m) := sum_le_sum fun m hm => (mem_filter.mp hm).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            have := ω_le_Ω m
            have : (ω m : ℝ) ≤ Ω m := by exact_mod_cast this
            linarith
    push_cast at hs
    rw [ht_def] at hge
    linarith
  have hE2 : (#E2 : ℝ) * L ≤ 104 * N ^ 2 := by
    have h := HardyRamanujan.card_far_mul_sq_le (N ^ 2) (by nlinarith) (by positivity : 0 < L / 2)
    rw [← hL₂_def, ← hE2_def, hL₂] at h
    push_cast at h
    have h2 : (#E2 : ℝ) * L * L ≤ 104 * N ^ 2 * L := by
      have : 3 * (Real.log 2 + L) + 132 ≤ 26 * L := by linarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ N ^ 2)
      nlinarith
    exact le_of_mul_le_mul_right h2 hL0
  -- the covering
  set f := fun p : ℕ × ℕ => p.1 * p.2
  have hcover : table N ⊆ image f (Bad ×ˢ Ioc 0 N) ∪ image f (Ioc 0 N ×ˢ Bad) ∪ E1 ∪ E2 := by
    intro m hm
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hm
    rw [mem_product] at hab
    obtain ⟨ha, hb⟩ := hab
    simp only [mem_union]
    by_cases hA : a ∈ Bad
    · exact Or.inl (Or.inl (Or.inl (mem_image_of_mem f (mem_product.mpr ⟨hA, hb⟩))))
    by_cases hB : b ∈ Bad
    · exact Or.inl (Or.inl (Or.inr (mem_image_of_mem f (mem_product.mpr ⟨ha, hB⟩))))
    have hmem : a * b ∈ Ioc 0 (N ^ 2) := by
      rw [mem_Ioc] at ha hb ⊢
      exact ⟨Nat.mul_pos ha.1 hb.1, by rw [sq]; exact Nat.mul_le_mul ha.2 hb.2⟩
    by_cases h1 : a * b ∈ E1
    · exact Or.inl (Or.inr h1)
    refine Or.inr (mem_filter.mpr ⟨hmem, ?_⟩)
    have hA' : |(ω a : ℝ) - L| < t := by
      by_contra h; exact hA (mem_filter.mpr ⟨ha, not_lt.mp h⟩)
    have hB' : |(ω b : ℝ) - L| < t := by
      by_contra h; exact hB (mem_filter.mpr ⟨hb, not_lt.mp h⟩)
    have h1' : (Ω (a * b) : ℝ) - ω (a * b) < t := by
      by_contra h; exact h1 (mem_filter.mpr ⟨hmem, not_lt.mp h⟩)
    have ha0 : a ≠ 0 := by rw [mem_Ioc] at ha; omega
    have hb0 : b ≠ 0 := by rw [mem_Ioc] at hb; omega
    have hΩ : (Ω (a * b) : ℝ) = Ω a + Ω b := by rw [Ω_mul ha0 hb0]; push_cast; ring
    have hωa : (ω a : ℝ) ≤ Ω a := by exact_mod_cast ω_le_Ω a
    have hωb : (ω b : ℝ) ≤ Ω b := by exact_mod_cast ω_le_Ω b
    rw [abs_lt] at hA' hB'
    rw [hL₂]
    refine le_trans ?_ (le_abs_self _)
    rw [ht_def] at hA' hB' h1'
    linarith [hA'.1, hB'.1]
  -- counting
  have hc1 : #(image f (Bad ×ˢ Ioc 0 N)) ≤ #Bad * N := by
    refine Finset.card_image_le.trans ?_
    rw [card_product, Nat.card_Ioc, Nat.sub_zero]
  have hc2 : #(image f (Ioc 0 N ×ˢ Bad)) ≤ #Bad * N := by
    refine Finset.card_image_le.trans ?_
    rw [card_product, Nat.card_Ioc, Nat.sub_zero, mul_comm]
  have hcard : #(table N) ≤ #Bad * N + #Bad * N + #E1 + #E2 := by
    refine (card_le_card hcover).trans ?_
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add hc1 hc2)
  have hcardR : (#(table N) : ℝ) ≤ 2 * (#Bad * N) + #E1 + #E2 := by
    have : ((#Bad * N + #Bad * N + #E1 + #E2 : ℕ) : ℝ) = 2 * (#Bad * N) + #E1 + #E2 := by
      push_cast; ring
    rw [← this]; exact_mod_cast hcard
  rw [le_div_iff₀ hL0]
  have hB2 : (#Bad : ℝ) * N * L ≤ 1600 * N * N := by
    have := mul_le_mul_of_nonneg_right hBad hN0
    nlinarith
  nlinarith

/-- **Erdős' multiplication table theorem**: the number of distinct entries of the `N × N`
multiplication table is `o(N²)`. -/
theorem tendsto_card_table_div :
    Tendsto (fun N : ℕ => (#(table N) : ℝ) / N ^ 2) atTop (𝓝 0) := by
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ => 3400 / Real.log (Real.log N)) atTop (𝓝 0) :=
    hll.const_div_atTop 3400
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hlim
  filter_upwards [hll.eventually_ge_atTop 6, eventually_ge_atTop 3] with N hL hN
  have hN0 : (0 : ℝ) < N ^ 2 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  rw [div_le_iff₀ hN0]
  have := card_table_le N hN hL
  calc (#(table N) : ℝ) ≤ 3400 * N ^ 2 / Real.log (Real.log N) := this
    _ = 3400 / Real.log (Real.log N) * N ^ 2 := by ring

end MultiplicationTable
