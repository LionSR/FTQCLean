/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.GoldbachSieve

/-!
# Prime pairs with a fixed difference: an upper bound from the Selberg sieve

For `h > 0` and `X ≥ 2`,

`#{p < X | p, p + h prime} ≤ 3200 H(2h)² X / (log X)² + 9 √X`, where `H(n) = ∏_{p ∣ n}(1 + 1/p)`

(`ShiftedPrimeSieve.card_le_log_sq`). This generalizes `TwinPrimeSieve` (`h = 2`) and is the
sieve input for Romanoff's theorem.

The proof sifts `n (n + h)`, `n < X`, by the primes `p ≤ z` with `p ∤ 2h`: the local density is
`τ(d)/d` (CRT, `card_crt`, `card_dvd_eq_sum`), the remainder is at most `τ(d)` (`abs_rem_le`),
and the main term is bounded below as for Goldbach representations
(`GoldbachSieve.log_le_sum_coprime`), giving `S(D) ≥ (log D)² / (32 H(2h)²)` (`Ssum_ge`).
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace ShiftedPrimeSieve

open TwinPrimeSieve
open GoldbachSieve (P P_dvd squarefree_P P_pos coprime_P dvd_P prime_ge_three H one_le_H
  log_le_sum_coprime)

/-- Two coprime congruence conditions `a ∣ n`, `b ∣ n + h` combine into one class. -/
lemma card_crt (X h a b : ℕ) (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    |(#{n ∈ range X | a ∣ n ∧ b ∣ n + h} : ℝ) - X / (a * b)| ≤ 1 := by
  obtain ⟨c, hca, hcb⟩ := Nat.chineseRemainder hab 0 (h * b - h)
  have e : {n ∈ range X | a ∣ n ∧ b ∣ n + h} = {n ∈ range X | n ≡ c [MOD a * b]} := by
    refine filter_congr fun n _ => ?_
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hab]
    have h1 : a ∣ n ↔ n ≡ c [MOD a] := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans hca.symm, fun h => h.trans hca⟩
    have h2 : b ∣ n + h ↔ n ≡ c [MOD b] := by
      have hhb : h ≤ h * b := Nat.le_mul_of_pos_right h hb
      have hb2 : h * b - h + h = h * b := by omega
      have h0 : h * b ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b h)
      constructor
      · intro hd
        refine Nat.ModEq.trans ?_ hcb.symm
        refine Nat.ModEq.add_right_cancel' h ?_
        rw [hb2]
        exact (Nat.modEq_zero_iff_dvd.mpr hd).trans h0.symm
      · intro hd
        have h3 : n + h ≡ h * b - h + h [MOD b] := (hd.trans hcb).add_right h
        rw [hb2] at h3
        exact Nat.modEq_zero_iff_dvd.mp (h3.trans h0)
    rw [h1, h2]
  rw [e]
  have := abs_card_modEq_sub_le X (a * b) c (Nat.mul_pos ha hb)
  push_cast at this
  exact this

/-- For `d` coprime to `h`, `d ∣ n (n + h)` splits uniquely as `a ∣ n`, `d / a ∣ n + h`. -/
lemma card_dvd_eq_sum (X h d : ℕ) (hd0 : 0 < d) (hcop : Nat.Coprime d h) :
    #{n ∈ range X | d ∣ n * (n + h)} =
      ∑ a ∈ d.divisors, #{n ∈ range X | a ∣ n ∧ d / a ∣ n + h} := by
  rw [card_eq_sum_card_fiberwise (f := fun n => Nat.gcd d n) (t := d.divisors)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d n, hd0.ne'⟩)]
  refine sum_congr rfl fun a ha => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun n _ => ?_)
  have had : a ∣ d := Nat.dvd_of_mem_divisors ha
  constructor
  · rintro ⟨hdvd, rfl⟩
    refine ⟨Nat.gcd_dvd_right d n, ?_⟩
    have hg0 : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_left n hd0
    have hcop := Nat.coprime_div_gcd_div_gcd hg0
    refine hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg0 ?_)
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d n),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)]
    exact hdvd
  · rintro ⟨han, hb⟩
    refine ⟨?_, Nat.dvd_antisymm ?_ (Nat.dvd_gcd had han)⟩
    · rw [← Nat.mul_div_cancel' had]; exact mul_dvd_mul han hb
    · have hc : Nat.Coprime (Nat.gcd d n) (d / a) := by
        have hcn : Nat.gcd (Nat.gcd d n) (d / a) ∣ n :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right d n)
        have hcn2 : Nat.gcd (Nat.gcd d n) (d / a) ∣ n + h := (Nat.gcd_dvd_right _ _).trans hb
        have hch : Nat.gcd (Nat.gcd d n) (d / a) ∣ h := (Nat.dvd_add_right hcn).mp hcn2
        have hcd : Nat.gcd (Nat.gcd d n) (d / a) ∣ d :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left d n)
        exact Nat.eq_one_of_dvd_coprimes hcop hcd hch
      refine hc.dvd_of_dvd_mul_right (k := Nat.gcd d n) ?_
      rw [Nat.mul_div_cancel' had]
      exact Nat.gcd_dvd_left d n

/-- The shifted-prime sieve problem: `{n (n + h) : n < X}` sifted by the primes `≤ z` not
dividing `2h`. -/
noncomputable def shiftSieve (h X z : ℕ) : BoundingSieve where
  support := (range X).image fun n => n * (n + h)
  prodPrimes := P h z
  prodPrimes_squarefree := squarefree_P h z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X
  nu := tauInv
  nu_mult := tauInv_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [tauInv_prime hp]; exact div_pos two_pos (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp hpP => by
    rw [tauInv_prime hp]
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast prime_ge_three hp hpP
    rw [div_lt_one (by linarith)]; linarith

lemma inj (h : ℕ) : Function.Injective fun n : ℕ => n * (n + h) := by
  refine StrictMono.injective fun a b hab => ?_
  exact Nat.mul_lt_mul'' hab (by omega)

/-- `|R_d| ≤ τ(d)` for the shifted-prime sieve. -/
lemma abs_rem_le (h X z d : ℕ) (hd : d ∣ (shiftSieve h X z).prodPrimes) :
    |(shiftSieve h X z).rem d| ≤ #d.divisors := by
  have hP : d ∣ P h z := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hP (P_pos h z)
  have hcop : Nat.Coprime d h :=
    ((coprime_P h z).coprime_dvd_left hP).coprime_dvd_right (dvd_mul_left h 2)
  have hsq : Squarefree d := (squarefree_P h z).squarefree_of_dvd hP
  have hms : (shiftSieve h X z).multSum d = #{n ∈ range X | d ∣ n * (n + h)} := by
    simp only [multSum, shiftSieve]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_image,
      card_image_of_injective _ (inj h)]
  have hrem : (shiftSieve h X z).rem d =
      ∑ a ∈ d.divisors, ((#{n ∈ range X | a ∣ n ∧ d / a ∣ n + h} : ℝ) - X / d) := by
    rw [rem, hms, card_dvd_eq_sum X h d hd0 hcop, sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [shiftSieve, tauInv_apply]
    push_cast
    ring
  rw [hrem]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ a ∈ d.divisors, |(#{n ∈ range X | a ∣ n ∧ d / a ∣ n + h} : ℝ) - X / d| ≤ 1 := by
    intro a ha
    have had : a ∣ d := Nat.dvd_of_mem_divisors ha
    have hmul : a * (d / a) = d := Nat.mul_div_cancel' had
    have hc : Nat.Coprime a (d / a) :=
      Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hsq)
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hd0
    have hb0 : 0 < d / a := Nat.div_pos (Nat.le_of_dvd hd0 had) ha0
    have h' := card_crt X h a (d / a) hc ha0 hb0
    have e : (a : ℝ) * ((d / a : ℕ) : ℝ) = d := by exact_mod_cast hmul
    rwa [e] at h'
  refine (sum_le_sum this).trans ?_
  simp

lemma tau_le_selbergTerms (h X z l : ℕ) (hl : l ∣ (shiftSieve h X z).prodPrimes) :
    (#l.divisors : ℝ) / l ≤ (shiftSieve h X z).selbergTerms l := by
  rw [selbergTerms_apply]
  have hν : (shiftSieve h X z).nu l = (#l.divisors : ℝ) / l := tauInv_apply l
  rw [hν]
  refine le_mul_of_one_le_right (by positivity) ?_
  refine one_le_prod₀ fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∣ (shiftSieve h X z).prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hl
  have h0 := (shiftSieve h X z).nu_pos_of_prime p hp' hpP
  have h1 := (shiftSieve h X z).nu_lt_one_of_prime p hp' hpP
  rw [one_le_inv₀ (by linarith)]
  linarith

/-- **The main-term bound**: `S(D) ≥ (log D)² / (32 H(2K)²)`. -/
lemma Ssum_ge (h X : ℕ) (hh : 0 < h) {D : ℝ} (hD : 1 ≤ D) :
    Real.log D ^ 2 / (32 * H (2 * h) ^ 2) ≤
      SelbergFundamental.Ssum (shiftSieve h X ⌊D⌋₊) D := by
  classical
  set s := shiftSieve h X ⌊D⌋₊
  set M := ⌊Real.sqrt D⌋₊
  set A := {k ∈ Icc 1 M | Squarefree k ∧ Nat.Coprime k (2 * h)}
  set Q := {q ∈ A ×ˢ A | Nat.Coprime q.1 q.2}
  have hMs : (M : ℝ) ≤ Real.sqrt D := Nat.floor_le (Real.sqrt_nonneg _)
  have hM2 : (M : ℝ) ^ 2 ≤ D := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg M) hMs 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M ∧ Squarefree a ∧ Nat.Coprime a (2 * h) := by
    intro a ha
    simp only [A, mem_filter, mem_Icc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2.1, ha.2.2⟩
  have hsq : (∑ a ∈ A, (1 : ℝ) / a) ^ 2 = ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    push_cast; rw [one_div_mul_one_div]
  set φ : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun y => (y.1 * y.2.1, y.1 * y.2.2)
  have hsub : A ×ˢ A ⊆ (Icc 1 M ×ˢ Q).image φ := by
    rintro ⟨a, b⟩ hx
    rw [mem_product] at hx
    obtain ⟨ha1, haM, hasq, hacop⟩ := hA a hx.1
    obtain ⟨hb1, hbM, hbsq, hbcop⟩ := hA b hx.2
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    rw [mem_image]
    refine ⟨(Nat.gcd a b, (a / Nat.gcd a b, b / Nat.gcd a b)), ?_, ?_⟩
    · simp only [Q, A, mem_product, mem_filter, mem_Icc]
      have hgM : Nat.gcd a b ≤ M := (Nat.le_of_dvd ha1 hga).trans haM
      refine ⟨⟨by omega, hgM⟩, ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd ha1 hga) hg0,
        (Nat.div_le_self a _).trans haM⟩, hasq.squarefree_of_dvd (Nat.div_dvd_of_dvd hga),
        hacop.coprime_dvd_left (Nat.div_dvd_of_dvd hga)⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hb1 hgb) hg0, (Nat.div_le_self b _).trans hbM⟩,
        hbsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hgb),
        hbcop.coprime_dvd_left (Nat.div_dvd_of_dvd hgb)⟩⟩,
        Nat.coprime_div_gcd_div_gcd hg0⟩
    · simp only [φ, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
  have hC : ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) ≤
      2 * ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    calc ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
        ≤ ∑ x ∈ (Icc 1 M ×ˢ Q).image φ, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ y ∈ Icc 1 M ×ˢ Q, (1 : ℝ) / (((φ y).1 * (φ y).2 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ g ∈ Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2) *
            ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
          rw [sum_mul_sum, sum_product]
          refine sum_congr rfl fun g _ => sum_congr rfl fun q _ => ?_
          simp only [φ]
          push_cast
          rw [one_div_mul_one_div]; ring_nf
      _ ≤ 2 * ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (BrunTitchmarsh.sum_inv_sq_le M)
            (sum_nonneg fun _ _ => by positivity)
  have hmaps : ∀ q ∈ Q, q.1 * q.2 ∈ SelbergFundamental.T s D := by
    intro q hq
    simp only [Q, mem_filter, mem_product] at hq
    obtain ⟨ha1, haM, hasq, hacop⟩ := hA q.1 hq.1.1
    obtain ⟨hb1, hbM, hbsq, hbcop⟩ := hA q.2 hq.1.2
    have hle : ((q.1 * q.2 : ℕ) : ℝ) ≤ D := by
      have : q.1 * q.2 ≤ M * M := Nat.mul_le_mul haM hbM
      have h' : ((q.1 * q.2 : ℕ) : ℝ) ≤ (M : ℝ) * M := by exact_mod_cast this
      nlinarith
    simp only [SelbergFundamental.T, mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, (P_pos _ _).ne'⟩, hle⟩
    exact dvd_P (Nat.squarefree_mul_iff.mpr ⟨hq.2, hasq, hbsq⟩)
      (Nat.coprime_mul_iff_left.mpr ⟨hacop, hbcop⟩)
      (Nat.le_floor hle)
  have hD' : ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) ≤
      ∑ l ∈ SelbergFundamental.T s D, (#l.divisors : ℝ) / l := by
    rw [← sum_fiberwise_of_maps_to' hmaps (fun l : ℕ => (1 : ℝ) / l)]
    refine sum_le_sum fun l hl => ?_
    rw [sum_const, nsmul_eq_mul, ← mul_one_div (#l.divisors : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hl).1).ne'
    have : #{q ∈ Q | q.1 * q.2 = l} ≤ #l.divisors := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        simp only [coe_filter, Set.mem_ofPred_eq] at hq
        simp only [Nat.mem_divisors, mem_coe]
        exact ⟨by rw [← hq.2]; exact dvd_mul_right _ _, hl0⟩
      · intro q hq q' hq' h
        simp only [coe_filter, Set.mem_ofPred_eq] at hq hq'
        have hq1 : 0 < q.1 := by
          simp only [Q, mem_filter, mem_product] at hq; exact (hA q.1 hq.1.1.1).1
        refine Prod.ext h (Nat.eq_of_mul_eq_mul_left hq1 ?_)
        rw [hq.2]; rw [h] at ⊢; exact hq'.2.symm
    exact_mod_cast this
  have hE : ∑ l ∈ SelbergFundamental.T s D, (#l.divisors : ℝ) / l ≤
      SelbergFundamental.Ssum s D :=
    sum_le_sum fun l hl => tau_le_selbergTerms h X _ l (SelbergFundamental.mem_T_dvd s hl)
  have hlow := log_le_sum_coprime hD (2 * h) (by omega)
  have hH := one_le_H (2 * h)
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD
  have hsq' : (Real.log D / (4 * H (2 * h))) ^ 2 ≤ (∑ a ∈ A, (1 : ℝ) / a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  have e : (Real.log D / (4 * H (2 * h))) ^ 2 = Real.log D ^ 2 / (16 * H (2 * h) ^ 2) := by
    field_simp; ring
  rw [e] at hsq'
  have e2 : Real.log D ^ 2 / (32 * H (2 * h) ^ 2) =
      Real.log D ^ 2 / (16 * H (2 * h) ^ 2) / 2 := by field_simp; ring
  rw [e2]
  linarith


/-- **Prime pairs `p, p + h` via the Selberg sieve** (explicit form): for `h > 0` and `D > 1`,
`#{p < X | p, p + h prime} ≤ D + 32 H(2h)² X / (log D)² + 8 D⁵`. -/
theorem card_le (h X : ℕ) (hh : 0 < h) {D : ℝ} (hD : 1 < D) :
    (#{p ∈ range X | p.Prime ∧ (p + h).Prime} : ℝ) ≤
      D + 32 * H (2 * h) ^ 2 * X / Real.log D ^ 2 + 8 * D ^ 5 := by
  set z := ⌊D⌋₊
  set s := shiftSieve h X z
  set R := {p ∈ range X | p.Prime ∧ (p + h).Prime}
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hsplit := card_filter_add_card_filter_not (s := R) (fun p => p ≤ z)
  have hsmall : #{p ∈ R | p ≤ z} ≤ z := by
    calc _ ≤ #(Icc 1 z) := by
          refine card_le_card fun p hp => ?_
          simp only [R, mem_filter] at hp
          rw [mem_Icc]; exact ⟨hp.1.2.1.one_lt.le, hp.2⟩
      _ = z := by simp
  have hbig : #{p ∈ R | ¬ p ≤ z} ≤ #{n ∈ range X | Nat.Coprime (P h z) (n * (n + h))} := by
    refine card_le_card fun p hp => ?_
    simp only [R, mem_filter] at hp ⊢
    refine ⟨hp.1.1, Nat.Coprime.mul_right ?_ ?_⟩
    · exact (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.1 (not_le.mp hp.2)).coprime_dvd_left
        (P_dvd h z)
    · exact (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.2 (by omega)).coprime_dvd_left
        (P_dvd h z)
  have hsift : s.siftedSum = #{n ∈ range X | Nat.Coprime (P h z) (n * (n + h))} := by
    simp only [siftedSum, s, shiftSieve]
    rw [sum_image fun x _ y _ hxy => inj h hxy, sum_boole]
  have hfund := SelbergFundamental.siftedSum_le s hD.le
  have hS := Ssum_ge h X hh hD.le
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hH := one_le_H (2 * h)
  have hmain : s.totalMass / SelbergFundamental.Ssum s D ≤
      32 * H (2 * h) ^ 2 * X / Real.log D ^ 2 := by
    have hN : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have hmass : s.totalMass = X := rfl
    have hl2 : 0 < Real.log D ^ 2 := by positivity
    have hS0 : 0 < Real.log D ^ 2 / (32 * H (2 * h) ^ 2) := by positivity
    rw [hmass, div_le_div_iff₀ (by linarith) hl2]
    have := mul_le_mul_of_nonneg_left hS hN
    calc (X : ℝ) * Real.log D ^ 2
        = (X : ℝ) * (Real.log D ^ 2 / (32 * H (2 * h) ^ 2)) * (32 * H (2 * h) ^ 2) := by
          field_simp
      _ ≤ (X : ℝ) * SelbergFundamental.Ssum s D * (32 * H (2 * h) ^ 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have herr : ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
      (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 8 * D ^ 5 := by
    set L := ⌊D ^ 2⌋₊
    have hcard : (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) ≤ D ^ 2 := by
      have h1 : #{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} ≤ L := by
        calc _ ≤ #(Icc 1 L) := by
              refine card_le_card fun d hd => ?_
              simp only [mem_filter, Nat.mem_divisors] at hd
              rw [mem_Icc]
              exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2),
                Nat.le_floor hd.2⟩
          _ = L := by simp
      calc _ ≤ (L : ℝ) := by exact_mod_cast h1
        _ ≤ D ^ 2 := Nat.floor_le (by positivity)
    calc ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
          (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d|
        ≤ ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2, 8 * D ^ 3 := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          have h1 := abs_rem_le h X z d (Nat.dvd_of_mem_divisors hd.1)
          have h2 := BrunTitchmarsh.card_divisors_sq_le d
          have h3 := card_divisors_le_of_le hD0 hd.2
          calc (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ (4 * d) * (2 * D) :=
                mul_le_mul h2 (h1.trans h3) (abs_nonneg _) (by positivity)
            _ ≤ (4 * D ^ 2) * (2 * D) := by nlinarith [hd.2]
            _ = 8 * D ^ 3 := by ring
      _ = (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) * (8 * D ^ 3) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (8 * D ^ 3) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * D ^ 5 := by ring
  have hz : (z : ℝ) ≤ D := Nat.floor_le hD0
  have htot : (#R : ℝ) ≤ z + s.siftedSum := by
    rw [hsift]
    have : #R ≤ z + #{n ∈ range X | Nat.Coprime (P h z) (n * (n + h))} := by omega
    exact_mod_cast this
  linarith

/-- **Prime pairs with difference `h` have density `O(H(2h)² X / log² X)`**: for `h > 0`,
`X ≥ 2`, `#{p < X | p, p + h prime} ≤ 3200 H(2h)² X / (log X)² + 9 √X`. -/
theorem card_le_log_sq (h X : ℕ) (hh : 0 < h) (hX : 2 ≤ X) :
    (#{p ∈ range X | p.Prime ∧ (p + h).Prime} : ℝ) ≤
      3200 * H (2 * h) ^ 2 * X / Real.log X ^ 2 + 9 * Real.sqrt X := by
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set D := (X : ℝ) ^ ((1 : ℝ) / 10)
  have hD : 1 < D := Real.one_lt_rpow hX1 (by norm_num)
  have h' := card_le h X hh hD
  have hlog : Real.log D = Real.log X / 10 := by
    rw [Real.log_rpow hX0]; ring
  have hD5 : D ^ 5 = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hDle : D ≤ Real.sqrt X := by
    rw [← hD5]
    have : (1 : ℝ) ≤ D := hD.le
    nlinarith [pow_le_pow_right₀ this (by norm_num : 1 ≤ 5)]
  rw [hlog, hD5] at h'
  have e : 32 * H (2 * h) ^ 2 * (X : ℝ) / (Real.log X / 10) ^ 2 =
      3200 * H (2 * h) ^ 2 * X / Real.log X ^ 2 := by
    rw [div_pow]; field_simp; ring
  rw [e] at h'
  linarith

end ShiftedPrimeSieve
