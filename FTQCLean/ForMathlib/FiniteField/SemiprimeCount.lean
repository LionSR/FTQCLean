/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SchnirelmannGoldbach
import FTQCLean.ForMathlib.FiniteField.MertensSecond

/-!
# Counting semiprimes: `π₂(X) ≍ X log log X / log X`

Let `π₂(X)` be the number of `n ≤ X` that are a product of two primes; it equals the number of
pairs of primes `p ≤ q` with `p q ≤ X` (`Semiprimes.card_pairs_eq_semiprimes`, via
`minFac (p q) = p`). Landau (1900) showed `π₂(X) ~ X log log X / log X`; we prove the order of
magnitude with explicit constants:

* `Semiprimes.card_pairs_le`: `π₂(X) ≤ 10 X (log log X + 11) / log X` for `X ≥ 4`;
* `Semiprimes.card_pairs_ge`: `X log log X ≤ 12 log X · π₂(X)` for `X ≥ exp (exp 1300)`.

## Proof

Write `π₂(X) = ∑_{p ≤ √X} #{q prime : p ≤ q ≤ X/p}`.

* **Upper bound.** Bound the inner count by `π(X/p)`. Chebyshev's
  `π(Y) ≤ log 4 · Y / log √Y + √Y` (`Chebyshev.pi_le_log4_mul_div`) with `Y = X/p ≥ √X`, and
  `log X ≤ 4 X^{1/4}`, give `π(X/p) ≤ 10 X / (p log X)` (`pi_div_le`). Mertens' second theorem
  bounds `∑_{p ≤ √X} 1/p`.
* **Lower bound.** Count only `q > √X`: the inner count is at least
  `π(X/p) - π(√X) ≥ X / (6 p log X) - 10 √X / log X` (`pi_sqrt_le`, and
  `π(n) ≥ n / (3 log n)` from `SchnirelmannGoldbach.card_primes_ge`). Summing and Mertens'
  theorem again give `π₂(X) ≥ (X / (6 log X)) (log log X - 12) - 100 X / log X`.
-/

open Finset Real

namespace Semiprimes

/-- Pairs of primes `p ≤ q` with `p q ≤ X`. -/
def pairs (X : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.primesLE X ×ˢ Nat.primesLE X).filter (fun pq => pq.1 ≤ pq.2 ∧ pq.1 * pq.2 ≤ X)

lemma mem_primesLE {p n : ℕ} : p ∈ Nat.primesLE n ↔ p ≤ n ∧ p.Prime := by
  rw [Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]

lemma minFac_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have h4 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have h2 := Nat.minFac_prime (show p * q ≠ 1 by omega)
  rcases (Nat.Prime.dvd_mul h2).mp (Nat.minFac_dvd (p * q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq h2 hp).mp h
  · have := (Nat.prime_dvd_prime_iff_eq h2 hq).mp h; omega

open scoped Classical in
/-- `#(pairs X)` is the number of semiprimes `n = p q ≤ X`. -/
theorem card_pairs_eq_semiprimes (X : ℕ) :
    #(pairs X) = #{n ∈ Icc 1 X | ∃ p q, p.Prime ∧ q.Prime ∧ n = p * q} := by
  have hinj : Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2) (pairs X) := by
    rintro ⟨p, q⟩ h ⟨p', q'⟩ h' (e : p * q = p' * q')
    simp only [pairs, coe_filter, mem_product, mem_primesLE, Set.mem_ofPred_eq] at h h'
    have hp : p = p' := by
      rw [← minFac_mul h.1.1.2 h.1.2.2 h.2.1, e, minFac_mul h'.1.1.2 h'.1.2.2 h'.2.1]
    subst hp
    have : q = q' := Nat.eq_of_mul_eq_mul_left h.1.1.2.pos e
    rw [this]
  rw [← card_image_of_injOn hinj]
  congr 1
  ext n
  simp only [mem_image, pairs, mem_filter, mem_product, mem_primesLE, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨⟨_, hp⟩, _, hq⟩, _, hpqX⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hp.pos hq.pos, hpqX⟩, p, q, hp, hq, rfl⟩
  · rintro ⟨⟨_, hnX⟩, p, q, hp, hq, rfl⟩
    have hp1 := hp.pos
    have hq1 := hq.pos
    refine ⟨min p q, max p q, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, min_le_max, ?_⟩, ?_⟩
    · exact (min_le_left _ _).trans (le_trans (Nat.le_mul_of_pos_right p hq1) hnX)
    · rcases min_choice p q with h | h <;> rw [h] <;> assumption
    · exact (max_le (Nat.le_mul_of_pos_right p hq1) (Nat.le_mul_of_pos_left q hp1)).trans hnX
    · rcases max_choice p q with h | h <;> rw [h] <;> assumption
    · rw [min_mul_max]; exact hnX
    · exact min_mul_max p q

lemma card_pairs_eq (X : ℕ) :
    #(pairs X) = ∑ p ∈ Nat.primesLE X, #{q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} := by
  rw [pairs, card_filter, sum_product]
  exact sum_congr rfl fun p _ => (card_filter _ _).symm

lemma log_le_four_mul_sqrt_sqrt {X : ℝ} (hX : 0 < X) : log X ≤ 4 * √(√X) := by
  have h : log X = 4 * log (√(√X)) := by
    rw [log_sqrt (sqrt_nonneg _), log_sqrt hX.le]; ring
  rw [h]
  have := log_le_sub_one_of_pos (show 0 < √(√X) by positivity)
  linarith

/-- `π(X/p) ≤ 10 (X/p) / log X` for `p ≤ √X`. -/
lemma pi_div_le (X p : ℕ) (hp : 2 ≤ p) (hpX : p * p ≤ X) :
    ((X / p).primeCounting : ℝ) ≤ 10 * X / (p * log X) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast (show 4 ≤ X by nlinarith)
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 0 < log (X : ℝ) := log_pos (by linarith)
  set Y := (X : ℝ) / p
  have hpp : (p : ℝ) * p ≤ X := by exact_mod_cast hpX
  have hpsq : (p : ℝ) ≤ √X := Real.le_sqrt_of_sq_le (by nlinarith)
  have hY : √(X : ℝ) ≤ Y := by
    rw [le_div_iff₀ hp0]
    calc √(X : ℝ) * p ≤ √X * √X := by gcongr
      _ = X := mul_self_sqrt hX0.le
  have hsX : (2 : ℝ) ≤ √X := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hX4
  have hY1 : 1 < Y := by linarith
  have h := Chebyshev.pi_le_log4_mul_div hY1
  rw [Nat.floor_div_eq_div] at h
  have hlogY : log (X : ℝ) / 4 ≤ log √Y := by
    rw [log_sqrt (by linarith)]
    have : log √(X : ℝ) ≤ log Y := log_le_log (by linarith) hY
    rw [log_sqrt hX0.le] at this
    linarith
  have h4 : log (4 : ℝ) < 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hl4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have t1 : log 4 * Y / log √Y ≤ 4 * log 4 * Y / log X := by
    rw [div_le_div_iff₀ (by linarith) hlogX]
    have : 0 ≤ log 4 * Y := by positivity
    nlinarith
  have t2 : √Y ≤ 4 * Y / log X := by
    have hss : √(√(X : ℝ)) ≤ √Y := sqrt_le_sqrt hY
    have hl := log_le_four_mul_sqrt_sqrt hX0
    rw [le_div_iff₀ hlogX]
    calc √Y * log X ≤ √Y * (4 * √(√X)) := by gcongr
      _ ≤ √Y * (4 * √Y) := by gcongr
      _ = 4 * Y := by rw [← mul_assoc, mul_comm √Y 4, mul_assoc, mul_self_sqrt (by linarith)]
  calc ((X / p).primeCounting : ℝ) ≤ log 4 * Y / log √Y + √Y := h
    _ ≤ 4 * log 4 * Y / log X + 4 * Y / log X := add_le_add t1 t2
    _ ≤ 10 * Y / log X := by
        rw [← add_div]; gcongr; nlinarith
    _ = 10 * X / (p * log X) := by simp only [Y]; field_simp

/-- **Upper bound for semiprimes**: `#{p ≤ q prime, p q ≤ X} ≤ 10 X (log log X + 11) / log X`
for `X ≥ 4`. -/
theorem card_pairs_le (X : ℕ) (hX : 4 ≤ X) :
    (#(pairs X) : ℝ) ≤ 10 * X * (log (log X) + 11) / log X := by
  set M := Nat.sqrt X
  have hM2 : 2 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX : 0 < log (X : ℝ) := log_pos (by exact_mod_cast (show 1 < X by omega))
  have step : ∀ p ∈ Nat.primesLE X, (#{q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} : ℝ) ≤
      if p ∈ Nat.primesLE M then 10 * X / (p * log X) else 0 := by
    intro p hp
    rw [mem_primesLE] at hp
    split_ifs with hpM
    · rw [mem_primesLE] at hpM
      refine le_trans ?_ (pi_div_le X p hp.2.two_le (Nat.le_sqrt.mp hpM.1))
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card fun q hq => by
        simp only [mem_filter, mem_primesLE] at hq ⊢
        exact ⟨(Nat.le_div_iff_mul_le hp.2.pos).mpr (by linarith [hq.2.2]), hq.1.2⟩
    · rw [mem_primesLE] at hpM
      have : {q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} = ∅ := by
        refine filter_eq_empty_iff.mpr fun q _ h => hpM ⟨?_, hp.2⟩
        exact Nat.le_sqrt.mpr (le_trans (Nat.mul_le_mul_left p h.1) h.2)
      rw [this]; simp
  have hsub : Nat.primesLE M ⊆ Nat.primesLE X := fun p hp => by
    rw [mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.sqrt_le_self X), hp.2⟩
  have hmert := Mertens.abs_sum_inv_sub_log_log_le M hM2
  have hM : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hloglog : log (log (M : ℝ)) ≤ log (log X) := by
    refine log_le_log (log_pos (by linarith)) (log_le_log (by linarith) ?_)
    exact_mod_cast Nat.sqrt_le_self X
  rw [card_pairs_eq]
  push_cast
  calc ∑ p ∈ Nat.primesLE X, (#{q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} : ℝ)
      ≤ ∑ p ∈ Nat.primesLE X, if p ∈ Nat.primesLE M then 10 * X / (p * log X) else 0 :=
        sum_le_sum step
    _ = ∑ p ∈ Nat.primesLE M, 10 * X / (p * log X) := by
        rw [← sum_filter]; congr 1; ext p; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    _ = 10 * X / log X * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun p _ => by field_simp
    _ ≤ 10 * X / log X * (log (log X) + 11) := by
        gcongr; linarith [(abs_le.mp hmert).2]
    _ = 10 * X * (log (log X) + 11) / log X := by ring


/-- `π(√X) ≤ 10 √X / log X`. -/
lemma pi_sqrt_le (X : ℕ) (hX : 4 ≤ X) :
    ((Nat.sqrt X).primeCounting : ℝ) ≤ 10 * √X / log X := by
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 0 < log (X : ℝ) := log_pos (by linarith)
  have hsX : (2 : ℝ) ≤ √X := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hX4
  have h := Chebyshev.pi_le_log4_mul_div (x := √X) (by linarith)
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at h
  have hl : log √(√(X : ℝ)) = log X / 4 := by
    rw [log_sqrt (sqrt_nonneg _), log_sqrt hX0.le]; ring
  have h4 : log (4 : ℝ) < 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hl4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have t2 : √(√(X : ℝ)) ≤ 4 * √X / log X := by
    rw [le_div_iff₀ hlogX]
    have hle := log_le_four_mul_sqrt_sqrt hX0
    calc √(√(X : ℝ)) * log X ≤ √(√X) * (4 * √(√X)) := by gcongr
      _ = 4 * (√(√X) * √(√X)) := by ring
      _ = 4 * √X := by rw [mul_self_sqrt (sqrt_nonneg _)]
  calc ((Nat.sqrt X).primeCounting : ℝ) ≤ log 4 * √X / log √(√X) + √(√X) := h
    _ = 4 * log 4 * √X / log X + √(√X) := by rw [hl]; field_simp
    _ ≤ 4 * log 4 * √X / log X + 4 * √X / log X := by gcongr
    _ ≤ 10 * √X / log X := by rw [← add_div]; gcongr; nlinarith [sqrt_nonneg (X : ℝ)]

/-- **Lower bound for semiprimes**: `X log log X ≤ 12 log X · #{p ≤ q prime, p q ≤ X}` for
`X ≥ exp (exp 1300)`. -/
theorem card_pairs_ge (X : ℕ) (hX : exp (exp 1300) ≤ X) :
    X * log (log X) ≤ 12 * log X * #(pairs X) := by
  have he10 : (10000 : ℝ) ≤ exp 10 := by
    have h := Real.exp_one_gt_d9
    have : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    calc (10000 : ℝ) ≤ 2.7182818283 ^ 10 := by norm_num
      _ ≤ exp 1 ^ 10 := by gcongr
  have he1300 : 10 ≤ exp (1300 : ℝ) := by
    have := add_one_le_exp (1300 : ℝ); linarith
  have hX' : (10000 : ℝ) ≤ X :=
    he10.trans ((exp_le_exp.mpr he1300).trans hX)
  have hXn : 10000 ≤ X := by exact_mod_cast hX'
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : exp 1300 ≤ log (X : ℝ) := by rw [le_log_iff_exp_le hX0]; exact hX
  have hlogX1 : 1 ≤ log (X : ℝ) := by
    have := add_one_le_exp (1300 : ℝ); linarith
  have hlogX0 : 0 < log (X : ℝ) := by linarith
  have hL : 1300 ≤ log (log (X : ℝ)) := by
    rw [le_log_iff_exp_le hlogX0]; exact hlogX
  set M := Nat.sqrt X
  have hM100 : 100 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hsX : (100 : ℝ) ≤ √X := by
    rw [show (100 : ℝ) = √10000 by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hX'
  have hMs : √(X : ℝ) / 2 ≤ M := by
    have := Real.real_sqrt_lt_nat_sqrt_succ (a := X)
    linarith
  have hM : (2 : ℝ) ≤ M := by linarith
  -- each prime `p ≤ √X` has at least `X / (6 p log X) - π(√X)` partners
  have hpart : ∀ p ∈ Nat.primesLE M,
      X / (6 * p * log X) - (M.primeCounting : ℝ) ≤
        #{q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} := by
    intro p hp
    rw [mem_primesLE] at hp
    have hp0 : 0 < p := hp.2.pos
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have hMp : M ≤ X / p := (Nat.le_div_iff_mul_le hp0).mpr
      ((Nat.mul_le_mul_left M hp.1).trans (Nat.sqrt_le X))
    have hsub : Nat.primesLE (X / p) \ Nat.primesLE M ⊆
        {q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} := by
      intro q hq
      simp only [mem_sdiff, mem_primesLE, not_and] at hq
      have hqM : M < q := by by_contra h; exact hq.2 (not_lt.mp h) hq.1.2
      simp only [mem_filter, mem_primesLE]
      have hq1 := (Nat.le_div_iff_mul_le hp0).mp hq.1.1
      exact ⟨⟨hq.1.1.trans (Nat.div_le_self _ _), hq.1.2⟩, by omega, by linarith⟩
    have hcard := le_card_sdiff (Nat.primesLE M) (Nat.primesLE (X / p))
    have hpi := SchnirelmannGoldbach.card_primes_ge (X / p) (hM100.trans hMp)
    have hXp1 : (1 : ℝ) ≤ (X / p : ℕ) := by exact_mod_cast (by omega : 1 ≤ X / p)
    have hXp : (X : ℝ) / p / 2 ≤ (X / p : ℕ) := by
      have := Nat.lt_div_mul_add (a := X) hp0
      have h2 : (X : ℝ) < ((X / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hlog : log ((X / p : ℕ) : ℝ) ≤ log X :=
      log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self X p)
    have hlog0 : 0 < log ((X / p : ℕ) : ℝ) := log_pos (by
      have : (100 : ℝ) ≤ (X / p : ℕ) := by exact_mod_cast hM100.trans hMp
      linarith)
    have h1 : (X : ℝ) / (6 * p * log X) ≤ (X / p : ℕ) / (3 * log ((X / p : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (X : ℝ) * (3 * log ((X / p : ℕ) : ℝ)) ≤ X * (3 * log X) := by gcongr
      have h3 : (X : ℝ) ≤ 2 * p * (X / p : ℕ) := by
        have := hXp; rw [div_div, div_le_iff₀ (by positivity)] at this; linarith
      nlinarith
    have hπ : (#(Nat.primesLE M) : ℝ) = M.primeCounting := by
      exact_mod_cast Nat.primesLE_card_eq_primeCounting M
    calc (X : ℝ) / (6 * p * log X) - M.primeCounting
        ≤ #(Nat.primesLE (X / p)) - #(Nat.primesLE M) := by
          rw [hπ]; gcongr; exact h1.trans hpi
      _ ≤ #(Nat.primesLE (X / p) \ Nat.primesLE M) := by
          have : (#(Nat.primesLE (X / p)) : ℝ) - #(Nat.primesLE M) ≤
              ((#(Nat.primesLE (X / p)) - #(Nat.primesLE M) : ℕ) : ℝ) := by
            rw [Nat.cast_sub (card_le_card fun q hq => by
              rw [mem_primesLE] at hq ⊢; exact ⟨hq.1.trans hMp, hq.2⟩)]
          exact this.trans (by exact_mod_cast hcard)
      _ ≤ _ := by exact_mod_cast card_le_card hsub
  have hsubM : Nat.primesLE M ⊆ Nat.primesLE X := fun p hp => by
    rw [mem_primesLE] at hp ⊢; exact ⟨hp.1.trans (Nat.sqrt_le_self X), hp.2⟩
  have hmert := Mertens.abs_sum_inv_sub_log_log_le M (by omega)
  have hlogM : log (X : ℝ) / 4 ≤ log M := by
    have h1 : log (√(X : ℝ) / 2) ≤ log M := log_le_log (by linarith) hMs
    rw [log_div (by linarith) (by norm_num), log_sqrt hX0.le] at h1
    have : log (2 : ℝ) < 1 := by have := Real.log_two_lt_d9; linarith
    have : exp 1300 ≥ 1301 := by have := add_one_le_exp (1300 : ℝ); linarith
    linarith
  have hloglogM : log (log (X : ℝ)) - log 4 ≤ log (log M) := by
    have := log_le_log (by positivity) hlogM
    rw [log_div hlogX0.ne' (by norm_num)] at this
    exact this
  have h4 : log (4 : ℝ) < 1.39 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hπM := pi_sqrt_le X (by omega)
  have hπM0 : (0 : ℝ) ≤ M.primeCounting := by positivity
  have hπsq : (M.primeCounting : ℝ) * M.primeCounting ≤ 100 * X / log X := by
    calc (M.primeCounting : ℝ) * M.primeCounting ≤ (10 * √X / log X) * (10 * √X / log X) :=
          mul_le_mul hπM hπM hπM0 (by positivity)
      _ = 100 * X / log X / log X := by
          rw [show (10 * √(X : ℝ) / log X) * (10 * √X / log X) =
            100 * (√X * √X) / log X / log X by ring, mul_self_sqrt hX0.le]
      _ ≤ 100 * X / log X := div_le_self (by positivity) hlogX1
  have hcardM : (#(Nat.primesLE M) : ℝ) = M.primeCounting := by
    exact_mod_cast Nat.primesLE_card_eq_primeCounting M
  have hsum : X / (6 * log X) * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) - 100 * X / log X ≤
      #(pairs X) := by
    rw [card_pairs_eq]
    push_cast
    calc X / (6 * log X) * ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) - 100 * X / log X
        ≤ ∑ p ∈ Nat.primesLE M, ((X : ℝ) / (6 * p * log X) - M.primeCounting) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcardM, mul_sum]
          have : ∑ i ∈ Nat.primesLE M, (X : ℝ) / (6 * log X) * (1 / i) =
              ∑ p ∈ Nat.primesLE M, (X : ℝ) / (6 * p * log X) :=
            sum_congr rfl fun p _ => by field_simp
          rw [this]; linarith
      _ ≤ ∑ p ∈ Nat.primesLE M, (#{q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} : ℝ) :=
          sum_le_sum hpart
      _ ≤ ∑ p ∈ Nat.primesLE X, (#{q ∈ Nat.primesLE X | p ≤ q ∧ p * q ≤ X} : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => by positivity
  have hS : log (log (X : ℝ)) - log 4 - 11 ≤ ∑ p ∈ Nat.primesLE M, 1 / (p : ℝ) := by
    linarith [(abs_le.mp hmert).1]
  have key : X / (6 * log X) * (log (log (X : ℝ)) - log 4 - 11) - 100 * X / log X ≤
      #(pairs X) := le_trans (by gcongr) hsum
  rw [← div_le_iff₀' (by positivity)]
  calc (X : ℝ) * log (log X) / (12 * log X)
      ≤ X / (6 * log X) * (log (log (X : ℝ)) - log 4 - 11) - 100 * X / log X := by
        have hXl : (0 : ℝ) < X / log X := by positivity
        calc (X : ℝ) * log (log X) / (12 * log X) = X / log X * (log (log X) / 12) := by ring
          _ ≤ X / log X * ((log (log X) - log 4 - 11) / 6 - 100) := by gcongr; linarith
          _ = _ := by ring
    _ ≤ #(pairs X) := key

end Semiprimes
