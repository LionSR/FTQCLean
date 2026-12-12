/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates

/-!
# Jordan's totient function

`J_k(n) = ∑_{d ∣ n} μ(d) (n/d)^k`, the number of `k`-tuples of residues mod `n` whose
gcd with `n` is `1`.

## Main results

* `JordanTotient.card_coprime_tuples`: `#{(a₁, …, a_k) ∈ {1, …, n}^k | gcd(n, a₁, …, a_k) = 1}
  = J_k(n)`, by Möbius inversion over the common divisor.
* `JordanTotient.sum_divisors_J`: `∑_{d ∣ n} J_k(d) = n^k`.
* `JordanTotient.J_prime_pow`: `J_k(p^a) = p^{ak} - p^{(a-1)k}`.
* `JordanTotient.J_mul`: multiplicativity.
* `JordanTotient.J_one`: `J_1 = φ`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace JordanTotient

/-- **Jordan's totient** `J_k(n) = ∑_{d ∣ n} μ(d) (n/d)^k`. -/
def J (k n : ℕ) : ℤ := ∑ d ∈ n.divisors, (μ d : ℤ) * ((n / d : ℕ) : ℤ) ^ k

/-- `∑_{d ∣ n} J_k(d) = n^k` (Möbius inversion). -/
theorem sum_divisors_J (k : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, J k d = (n : ℤ) ^ k := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := J k)
    (g := fun n => (n : ℤ) ^ k)).mpr (fun m _ => by
      simp only [Int.cast_id]
      rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * (b : ℤ) ^ k)]
      rfl) n hn
  exact h

/-- `J_k(p^a) = p^{ak} - p^{(a-1)k}` for a prime `p` and `a ≥ 1`. -/
theorem J_prime_pow (k : ℕ) {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    J k (p ^ a) = (p : ℤ) ^ (a * k) - (p : ℤ) ^ ((a - 1) * k) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  unfold J
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
  have hzero : ∑ i ∈ range b, (μ (p ^ (i + 1 + 1)) : ℤ) *
      ((p ^ (b + 1) / p ^ (i + 1 + 1) : ℕ) : ℤ) ^ k = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [hzero, zero_add, Nat.add_sub_cancel]
  simp only [zero_add, pow_zero, pow_one, moebius_apply_one, Nat.div_one,
    moebius_apply_prime hp, one_mul]
  rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  push_cast
  rw [← pow_succ, ← pow_mul, add_mul, one_mul, pow_add]
  ring

lemma J_eq_apply (k n : ℕ) : J k n = ((μ : ArithmeticFunction ℤ) * ↑(pow k)) n := by
  rw [mul_apply, J, ← Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * ((b : ℕ) : ℤ) ^ k)]
  refine sum_congr rfl fun x hx => ?_
  have hx2 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).ne'
  simp [natCoe_apply, pow_apply, hx2]

/-- Jordan's totient is multiplicative. -/
theorem J_mul (k : ℕ) {m n : ℕ} (h : m.Coprime n) : J k (m * n) = J k m * J k n := by
  simp only [J_eq_apply]
  exact (isMultiplicative_moebius.mul isMultiplicative_pow.natCast).map_mul_of_coprime h

/-- `J_1 = φ`. -/
theorem J_one (n : ℕ) : J 1 n = Nat.totient n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [J]
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (Nat.totient n : ℤ))
    (g := fun n => (n : ℤ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n) n hn
  simp only [Int.cast_id] at h
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * (b : ℤ))] at h
  simp only [J, pow_one]
  exact h

/-- `k`-tuples from `{1, …, n}`. -/
abbrev tuples (k n : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => Ioc 0 n

lemma card_dvd (k : ℕ) {n d : ℕ} :
    #{v ∈ tuples k n | ∀ i, d ∣ v i} = (n / d) ^ k := by
  have e : {v ∈ tuples k n | ∀ i, d ∣ v i} =
      Fintype.piFinset fun _ : Fin k => {x ∈ Ioc 0 n | d ∣ x} := by
    ext v
    simp only [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [e, Fintype.card_piFinset, Nat.Ioc_filter_dvd_card_eq_div, prod_const, card_univ,
    Fintype.card_fin]

/-- **Counting interpretation**: `J_k(n)` is the number of `k`-tuples `(a₁, …, a_k)` from
`{1, …, n}` (i.e. residues mod `n`) with `gcd(n, a₁, …, a_k) = 1`. -/
theorem card_coprime_tuples (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (#{v ∈ tuples k n | Nat.gcd n (univ.gcd v) = 1} : ℤ) = J k n := by
  have h1 : (#{v ∈ tuples k n | Nat.gcd n (univ.gcd v) = 1} : ℤ) =
      ∑ v ∈ tuples k n, ∑ d ∈ n.divisors, if d ∣ Nat.gcd n (univ.gcd v) then (μ d : ℤ) else 0 := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter]
    have e : {d ∈ n.divisors | d ∣ Nat.gcd n (univ.gcd v)} = (Nat.gcd n (univ.gcd v)).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, (Nat.gcd_pos_of_pos_left _ hn).ne'⟩
      · rintro ⟨h, _⟩; exact ⟨⟨h.trans (Nat.gcd_dvd_left _ _), hn.ne'⟩, h⟩
    rw [e, ElementaryEstimates.sum_divisors_moebius]
  rw [h1, sum_comm]
  unfold J
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have e : {v ∈ tuples k n | d ∣ Nat.gcd n (univ.gcd v)} = {v ∈ tuples k n | ∀ i, d ∣ v i} := by
    refine filter_congr fun v _ => ?_
    rw [Nat.dvd_gcd_iff, Finset.dvd_gcd_iff]
    simp [hdn]
  rw [e, card_dvd]
  push_cast
  rfl

end JordanTotient
