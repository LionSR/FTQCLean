/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.GoldbachSieve
import FTQCLean.ForMathlib.FiniteField.MertensSecond
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Romanoff's lemma

With `H(n) = ∏_{p ∣ n} (1 + 1/p)` we prove (`RomanoffLemma.sum_H_sq_le`)

`∑_{m ≤ L} H(2^m - 1)² ≤ 2048 e³⁶ L`.

This is the arithmetic input to Romanoff's theorem that the integers `p + 2^k` have positive
lower density.

## Proof

* `H(n)² ≤ ∏_{p ∣ n}(1 + 3/p) = ∑_{T ⊆ primes of n} ∏_{p ∈ T} 3/p` (`H_sq_le`).
* Swap the sums. A set `T` of odd primes lies in the primes of `2^m - 1` iff `e(T) ∣ m`, where
  `e(T)` is the order of `2` modulo `∏ T` (`dvd_iff_ord_dvd`). So `T` is counted `⌊L / e(T)⌋`
  times, and the sum is `≤ L ∑_{T, e(T) ≤ L} f(T) / e(T)`.
* **Dyadic decomposition.** If `2^j ≤ e(T) < 2^{j+1}`, then `T` consists of primes dividing some
  `2^m - 1` with `m ≤ 2^{j+1}` (the set `Q(2^{j+1})`). Each `T` is counted once, so the `j`-th
  block is at most `2^{-j} ∏_{p ∈ Q(2^{j+1})} (1 + 3/p)`.
* `Q(E)` has at most `E²` elements, so Mertens' second theorem bounds the product by
  `e³⁶ (log(E² + 3))³ ≤ 8 e³⁶ (j + 2)³` (`prod_Q_le`). Finally `∑_j (j+2)³ / 2^j ≤ 256`.
-/

open Finset Real

namespace RomanoffLemma

open GoldbachSieve (H one_le_H)

/-- The multiplicative order of `2` modulo `d`. -/
noncomputable def ord (d : ℕ) : ℕ := orderOf (2 : ZMod d)

lemma dvd_iff_ord_dvd (d m : ℕ) : d ∣ 2 ^ m - 1 ↔ ord d ∣ m := by
  rw [ord, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  exact sub_eq_zero

lemma two_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : 2 ^ m - 1 ≠ 0 := by
  have := Nat.one_lt_two_pow hm.ne'
  omega

lemma subset_iff_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {m : ℕ} (hm : 0 < m) :
    T ⊆ (2 ^ m - 1).primeFactors ↔ (∏ p ∈ T, p) ∣ 2 ^ m - 1 := by
  constructor
  · intro h
    exact prod_primes_dvd _ (fun p hp => (hT p hp).prime) fun p hp =>
      Nat.dvd_of_mem_primeFactors (h hp)
  · intro h p hp
    exact Nat.mem_primeFactors.mpr ⟨hT p hp, (dvd_prod_of_mem _ hp).trans h,
      two_pow_sub_one_ne_zero hm⟩

/-- The primes dividing some `2^m - 1` with `1 ≤ m ≤ E`. -/
def Q (E : ℕ) : Finset ℕ := (Ioc 0 E).biUnion fun m => (2 ^ m - 1).primeFactors

lemma prime_of_mem_Q {E p : ℕ} (hp : p ∈ Q E) : p.Prime := by
  obtain ⟨m, _, hm⟩ := mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hm

lemma subset_Q {E m : ℕ} (hm : m ∈ Ioc 0 E) : (2 ^ m - 1).primeFactors ⊆ Q E :=
  fun _ hp => mem_biUnion.mpr ⟨m, hm, hp⟩

lemma card_primeFactors_lt {n m : ℕ} (hn : 0 < n) (h : n < 2 ^ m) : #n.primeFactors < m := by
  have h1 : 2 ^ #n.primeFactors ≤ ∏ p ∈ n.primeFactors, p :=
    pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h3 : 2 ^ #n.primeFactors < 2 ^ m := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3

lemma card_Q_le (E : ℕ) : #(Q E) ≤ E ^ 2 := by
  calc #(Q E) ≤ ∑ m ∈ Ioc 0 E, #(2 ^ m - 1).primeFactors := by
        rw [Q]; exact card_biUnion_le
    _ ≤ ∑ m ∈ Ioc 0 E, E := by
        refine sum_le_sum fun m hm => ?_
        rw [mem_Ioc] at hm
        have h1 := Nat.one_lt_two_pow hm.1.ne'
        have := card_primeFactors_lt (n := 2 ^ m - 1) (m := m) (by omega) (by omega)
        omega
    _ = E ^ 2 := by simp [sq]

lemma one_add_sq_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 + x) ^ 2 ≤ 1 + 3 * x := by nlinarith

lemma H_sq_le (n : ℕ) : H n ^ 2 ≤ ∏ p ∈ n.primeFactors, (1 + 3 / (p : ℝ)) := by
  rw [H, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have := one_add_sq_le (x := 1 / (p : ℝ)) (by positivity) (by rw [div_le_one] <;> linarith)
  calc (1 + 1 / (p : ℝ)) ^ 2 ≤ 1 + 3 * (1 / p) := this
    _ = 1 + 3 / p := by ring

/-- `∏_{p ∈ Q(E)} (1 + 3/p) ≤ e³⁶ (log (E² + 3))³`, via Mertens' second theorem. -/
lemma prod_Q_le (E : ℕ) :
    ∏ p ∈ Q E, (1 + 3 / (p : ℝ)) ≤ exp 36 * log (E ^ 2 + 3 : ℕ) ^ 3 := by
  set M := E ^ 2 + 3
  have hM2 : 2 ≤ M := by omega
  have hM : (3 : ℝ) ≤ M := by exact_mod_cast (by omega : 3 ≤ M)
  rw [← prod_filter_mul_prod_filter_not (Q E) (fun p => p ≤ M)]
  have hlogM : 1 < log M := by
    rw [lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hsmall : ∏ p ∈ Q E with p ≤ M, (1 + 3 / (p : ℝ)) ≤ exp 33 * log M ^ 3 := by
    calc ∏ p ∈ Q E with p ≤ M, (1 + 3 / (p : ℝ))
        ≤ ∏ p ∈ Nat.primesLE M, (1 + 3 / (p : ℝ)) := by
          refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => ?_) (fun _ _ => by positivity)
            fun _ _ _ => le_add_of_nonneg_right (by positivity)
          rw [mem_filter] at hp
          exact Nat.mem_primesLE.mpr ⟨hp.2, prime_of_mem_Q hp.1⟩
      _ ≤ exp (∑ p ∈ Nat.primesLE M, 3 / (p : ℝ)) :=
          prod_one_add_le_exp_sum _ fun _ => by positivity
      _ ≤ exp (3 * log (log M) + 33) := by
          refine exp_le_exp.mpr ?_
          have h := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le M hM2)).2
          have e : ∑ p ∈ Nat.primesLE M, 3 / (p : ℝ) = 3 * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [e]; linarith
      _ = exp 33 * log M ^ 3 := by
          have e : (3 : ℝ) * log (log M) = log (log M ^ 3) := by
            rw [Real.log_pow]; norm_num
          rw [add_comm, exp_add, e, exp_log (by positivity)]
  have hbig : ∏ p ∈ Q E with ¬ p ≤ M, (1 + 3 / (p : ℝ)) ≤ exp 3 := by
    calc ∏ p ∈ Q E with ¬ p ≤ M, (1 + 3 / (p : ℝ))
        ≤ ∏ p ∈ Q E with ¬ p ≤ M, (1 + 3 / (M : ℝ)) := by
          refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
          rw [mem_filter] at hp
          have : (M : ℝ) ≤ p := by exact_mod_cast (not_le.mp hp.2).le
          have h3 : 3 / (p : ℝ) ≤ 3 / M :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) this
          linarith
      _ = (1 + 3 / (M : ℝ)) ^ #{p ∈ Q E | ¬ p ≤ M} := prod_const _
      _ ≤ (1 + 3 / (M : ℝ)) ^ M := by
          refine pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) ?_
          have := card_Q_le E
          have := card_filter_le (Q E) (fun p => ¬ p ≤ M)
          omega
      _ ≤ exp (3 / M) ^ M := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have := add_one_le_exp (3 / (M : ℝ)); linarith
      _ = exp 3 := by
          rw [← exp_nat_mul]; congr 1; field_simp
  have hs0 : 0 ≤ ∏ p ∈ Q E with p ≤ M, (1 + 3 / (p : ℝ)) := prod_nonneg fun _ _ => by positivity
  calc (∏ p ∈ Q E with p ≤ M, (1 + 3 / (p : ℝ))) * ∏ p ∈ Q E with ¬ p ≤ M, (1 + 3 / (p : ℝ))
      ≤ (exp 33 * log M ^ 3) * exp 3 := mul_le_mul hsmall hbig (prod_nonneg fun _ _ => by
        positivity) (by positivity)
    _ = exp 36 * log M ^ 3 := by rw [show (36 : ℝ) = 33 + 3 by norm_num, exp_add]; ring

lemma pow_bound (j : ℕ) : 2 ^ j * (j + 2) ^ 3 ≤ 64 * 3 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.lt_or_ge j 5 with hj | hj
    · interval_cases j <;> norm_num
    · have h1 : 25 ≤ j * j := Nat.mul_le_mul hj hj
      have h2 : 25 * j ≤ j * j * j := Nat.mul_le_mul_right j h1
      have key : 2 * (j + 1 + 2) ^ 3 ≤ 3 * (j + 2) ^ 3 := by ring_nf; nlinarith
      calc 2 ^ (j + 1) * (j + 1 + 2) ^ 3 = 2 ^ j * (2 * (j + 1 + 2) ^ 3) := by ring
        _ ≤ 2 ^ j * (3 * (j + 2) ^ 3) := Nat.mul_le_mul_left _ key
        _ = 3 * (2 ^ j * (j + 2) ^ 3) := by ring
        _ ≤ 3 * (64 * 3 ^ j) := Nat.mul_le_mul_left _ ih
        _ = 64 * 3 ^ (j + 1) := by ring

lemma sum_dyadic_le (J : ℕ) : ∑ j ∈ range J, ((j : ℝ) + 2) ^ 3 / 2 ^ j ≤ 256 := by
  have h : ∀ j : ℕ, ((j : ℝ) + 2) ^ 3 / 2 ^ j ≤ 64 * (3 / 4 : ℝ) ^ j := by
    intro j
    have hn : ((2 ^ j * (j + 2) ^ 3 : ℕ) : ℝ) ≤ ((64 * 3 ^ j : ℕ) : ℝ) := by
      exact_mod_cast pow_bound j
    push_cast at hn
    rw [div_le_iff₀ (by positivity), div_pow]
    have e : (64 : ℝ) * (3 ^ j / 4 ^ j) * 2 ^ j = 64 * 3 ^ j / 2 ^ j := by
      rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  calc ∑ j ∈ range J, ((j : ℝ) + 2) ^ 3 / 2 ^ j ≤ ∑ j ∈ range J, 64 * (3 / 4 : ℝ) ^ j :=
        sum_le_sum fun j _ => h j
    _ = 64 * ∑ j ∈ Ico 0 J, (3 / 4 : ℝ) ^ j := by rw [← mul_sum, range_eq_Ico]
    _ ≤ 64 * ((3 / 4 : ℝ) ^ 0 / (1 - 3 / 4)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
          (by norm_num)
    _ = 256 := by norm_num

lemma log_le_two_mul (j : ℕ) : log (((2 ^ (j + 1)) ^ 2 + 3 : ℕ) : ℝ) ≤ 2 * (j + 2) := by
  have h : (2 ^ (j + 1)) ^ 2 + 3 ≤ 2 ^ (2 * j + 4) := by
    have ha : (2 ^ (j + 1)) ^ 2 = 2 ^ (2 * j + 2) := by rw [← pow_mul]; ring_nf
    have hb : 2 ^ (2 * j + 4) = 2 ^ (2 * j + 2) * 4 := by
      rw [show 2 * j + 4 = (2 * j + 2) + 2 by ring, pow_add]; norm_num
    rw [ha, hb]
    have := Nat.one_le_two_pow (n := 2 * j + 2)
    omega
  have h' : ((((2 ^ (j + 1)) ^ 2 + 3 : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (2 * j + 4) := by exact_mod_cast h
  calc log (((2 ^ (j + 1)) ^ 2 + 3 : ℕ) : ℝ) ≤ log ((2 : ℝ) ^ (2 * j + 4)) :=
        log_le_log (by positivity) h'
    _ = (2 * j + 4 : ℕ) * log 2 := by rw [Real.log_pow]
    _ ≤ (2 * j + 4 : ℕ) * 1 := mul_le_mul_of_nonneg_left
        (by have := Real.log_two_lt_d9; linarith) (by positivity)
    _ = 2 * (j + 2) := by push_cast; ring

/-- **Romanoff's lemma**: `∑_{m ≤ L} H(2^m - 1)² ≤ 2048 e³⁶ L`, where
`H(n) = ∏_{p ∣ n} (1 + 1/p)`. -/
theorem sum_H_sq_le (L : ℕ) :
    ∑ m ∈ Ioc 0 L, H (2 ^ m - 1) ^ 2 ≤ 2048 * exp 36 * L := by
  classical
  set f : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (3 / (p : ℝ))
  have hf0 : ∀ T, 0 ≤ f T := fun T => prod_nonneg fun _ _ => by positivity
  set e : Finset ℕ → ℕ := fun T => ord (∏ p ∈ T, p)
  have hTp : ∀ {E : ℕ}, ∀ T ∈ (Q E).powerset, ∀ p ∈ T, p.Prime :=
    fun T hT p hp => prime_of_mem_Q (mem_powerset.mp hT hp)
  have step1 : ∀ m ∈ Ioc 0 L, H (2 ^ m - 1) ^ 2 ≤
      ∑ T ∈ (Q L).powerset, if T ⊆ (2 ^ m - 1).primeFactors then f T else 0 := by
    intro m hm
    refine (H_sq_le _).trans (le_of_eq ?_)
    rw [prod_one_add, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans (subset_Q hm), h⟩, fun h => h.2⟩
  have hcount : ∀ T ∈ (Q L).powerset,
      #{m ∈ Ioc 0 L | T ⊆ (2 ^ m - 1).primeFactors} = L / e T := by
    intro T hT
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine congrArg card (filter_congr fun m hm => ?_)
    rw [subset_iff_dvd (hTp T hT) (mem_Ioc.mp hm).1, dvd_iff_ord_dvd]
  set g : Finset ℕ → ℝ := fun T => if 0 < e T ∧ e T ≤ L then f T / e T else 0
  have step3 : ∀ T, f T * ((L / e T : ℕ) : ℝ) ≤ L * g T := by
    intro T
    simp only [g]
    split_ifs with h
    · have : ((L / e T : ℕ) : ℝ) ≤ L / e T := Nat.cast_div_le
      calc f T * ((L / e T : ℕ) : ℝ) ≤ f T * (L / e T) := mul_le_mul_of_nonneg_left this (hf0 T)
        _ = L * (f T / e T) := by ring
    · have : L / e T = 0 := by
        rcases Nat.eq_zero_or_pos (e T) with h0 | h0
        · rw [h0, Nat.div_zero]
        · exact Nat.div_eq_of_lt (not_le.mp fun h' => h ⟨h0, h'⟩)
      rw [this]; simp
  set J := Nat.log 2 L
  set R := {T ∈ (Q L).powerset | 0 < e T ∧ e T ≤ L}
  have hmaps : ∀ T ∈ R, Nat.log 2 (e T) ∈ range (J + 1) := by
    intro T hT
    rw [mem_filter] at hT
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hT.2.2)
  have hfiber : ∀ j ∈ range (J + 1), ∑ T ∈ R with Nat.log 2 (e T) = j, f T / e T ≤
      8 * exp 36 * (((j : ℝ) + 2) ^ 3 / 2 ^ j) := by
    intro j _
    set Q' := Q (2 ^ (j + 1))
    have hsub : {T ∈ R | Nat.log 2 (e T) = j} ⊆ Q'.powerset := by
      intro T hT
      simp only [R, mem_filter] at hT
      obtain ⟨⟨hTQ, he0, _⟩, hj⟩ := hT
      have hT' : T ⊆ (2 ^ e T - 1).primeFactors :=
        (subset_iff_dvd (hTp T hTQ) he0).mpr ((dvd_iff_ord_dvd _ _).mpr dvd_rfl)
      have hlt : e T < 2 ^ (j + 1) := by
        rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      exact mem_powerset.mpr (hT'.trans (subset_Q (mem_Ioc.mpr ⟨he0, hlt.le⟩)))
    calc ∑ T ∈ R with Nat.log 2 (e T) = j, f T / e T
        ≤ ∑ T ∈ R with Nat.log 2 (e T) = j, f T / 2 ^ j := by
          refine sum_le_sum fun T hT => ?_
          simp only [R, mem_filter] at hT
          have h2 : (2 : ℝ) ^ j ≤ e T := by
            have := Nat.pow_log_le_self 2 hT.1.2.1.ne'
            rw [hT.2] at this
            exact_mod_cast this
          exact div_le_div_of_nonneg_left (hf0 T) (by positivity) h2
      _ = (∑ T ∈ R with Nat.log 2 (e T) = j, f T) / 2 ^ j := by rw [Finset.sum_div]
      _ ≤ (∑ T ∈ Q'.powerset, f T) / 2 ^ j :=
          div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub
            fun T _ _ => hf0 T) (by positivity)
      _ = (∏ p ∈ Q', (1 + 3 / (p : ℝ))) / 2 ^ j := by rw [prod_one_add]
      _ ≤ (exp 36 * (2 * ((j : ℝ) + 2)) ^ 3) / 2 ^ j := by
          refine div_le_div_of_nonneg_right ((prod_Q_le _).trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (log_le_two_mul j) 3)
            (by positivity)
          exact log_nonneg (by exact_mod_cast (by omega : 1 ≤ (2 ^ (j + 1)) ^ 2 + 3))
      _ = 8 * exp 36 * (((j : ℝ) + 2) ^ 3 / 2 ^ j) := by ring
  have step4 : ∑ T ∈ (Q L).powerset, g T ≤ 2048 * exp 36 := by
    rw [← sum_filter]
    have e1 : ∑ T ∈ R, f T / e T = ∑ j ∈ range (J + 1),
        ∑ T ∈ R with Nat.log 2 (e T) = j, f T / e T := (sum_fiberwise_of_maps_to hmaps _).symm
    calc ∑ T ∈ R, f T / e T = _ := e1
      _ ≤ ∑ j ∈ range (J + 1), 8 * exp 36 * (((j : ℝ) + 2) ^ 3 / 2 ^ j) := sum_le_sum hfiber
      _ = 8 * exp 36 * ∑ j ∈ range (J + 1), ((j : ℝ) + 2) ^ 3 / 2 ^ j := by rw [mul_sum]
      _ ≤ 8 * exp 36 * 256 := mul_le_mul_of_nonneg_left (sum_dyadic_le _) (by positivity)
      _ = 2048 * exp 36 := by ring
  calc ∑ m ∈ Ioc 0 L, H (2 ^ m - 1) ^ 2
      ≤ ∑ m ∈ Ioc 0 L, ∑ T ∈ (Q L).powerset, (if T ⊆ (2 ^ m - 1).primeFactors then f T else 0) :=
        sum_le_sum step1
    _ = ∑ T ∈ (Q L).powerset, ∑ m ∈ Ioc 0 L,
          (if T ⊆ (2 ^ m - 1).primeFactors then f T else 0) := by rw [sum_comm]
    _ = ∑ T ∈ (Q L).powerset, f T * ((L / e T : ℕ) : ℝ) := by
        refine sum_congr rfl fun T hT => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, hcount T hT, mul_comm]
    _ ≤ ∑ T ∈ (Q L).powerset, L * g T := sum_le_sum fun T _ => step3 T
    _ = L * ∑ T ∈ (Q L).powerset, g T := by rw [mul_sum]
    _ ≤ L * (2048 * exp 36) := mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2048 * exp 36 * L := by ring

end RomanoffLemma
