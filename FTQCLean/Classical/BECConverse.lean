/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.PolarBECDecoding

/-!
# The converse coding theorem for the binary erasure channel

No code of rate above `1 - ε` can be decoded on the binary erasure channel with non-vanishing
probability. With the polar codes of `PolarBEC.exists_polar_code` this pins the erasure capacity
at exactly `1 - ε`.

**Erasure patterns.** Each of the `N` positions is erased independently with probability `ε`,
so the pattern `E` has probability `∏_p (ε if E p, else 1 - ε)` (`BEC.weight`). Sums of products
over patterns factor position by position (`BEC.sum_prod`), which gives the mean `ε N` and the
variance `ε (1 - ε) N` of the number of erasures (`BEC.sum_weight_sq`), and Chebyshev's
inequality (`BEC.prob_erased_le`): at most `t < ε N` erasures occur with probability at most
`ε (1 - ε) N / (ε N - t)²`.

**Counting.** If the messages `D` are determined by the unerased symbols of their codewords
over an alphabet of `q` letters, then `|D| ≤ q^{N - #erased}` (`BEC.card_le_of_injOn`). So
`q^k ≤ |D|` forces at most `N - k` erasures, and for `k ≥ R N` with `R > 1 - ε` the success
probability is at most `ε (1 - ε) / ((ε - (1 - R))² N)` (`BEC.prob_injOn_le`), which tends to
`0`. For polar codes (`PolarBEC.prob_good_le`), information sets of size `R 2^n` with
`R > 1 - ε` have all their bits determined with probability at most
`ε (1 - ε) / ((ε - (1 - R))² 2^n)`.

## References

* P. Elias, *Coding for two noisy channels*, Information Theory, 3rd London Symposium (1955).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.1.5.
-/

open Finset

namespace BEC

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The probability of the erasure pattern `E`. -/
def weight (ε : ℝ) (E : P → Bool) : ℝ := ∏ p, if E p then ε else 1 - ε

/-- The number of erased positions. -/
def erased (E : P → Bool) : ℕ := #{p | E p = true}

omit [DecidableEq P] in
theorem weight_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (E : P → Bool) : 0 ≤ weight ε E :=
  Finset.prod_nonneg fun p _ => by split_ifs <;> linarith

/-- Sums of products over erasure patterns factor position by position. -/
theorem sum_prod (F : P → Bool → ℝ) :
    ∑ E : P → Bool, ∏ p, F p (E p) = ∏ p, (F p true + F p false) := by
  rw [← Fintype.prod_sum]
  simp

theorem sum_weight (ε : ℝ) : ∑ E : P → Bool, weight ε E = 1 := by
  simp only [weight]
  rw [sum_prod (fun _ b => if b then ε else 1 - ε)]
  simp

/-- The centred indicator of an erasure. -/
def dev (ε : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - ε

omit [DecidableEq P] in
theorem erased_sub (ε : ℝ) (E : P → Bool) :
    (erased E : ℝ) - ε * Fintype.card P = ∑ p, dev ε (E p) := by
  simp only [erased, dev, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- The covariance of two erasure indicators: `ε (1 - ε)` on the diagonal, `0` off it. -/
theorem sum_weight_dev_mul (ε : ℝ) (p q : P) :
    ∑ E : P → Bool, weight ε E * (dev ε (E p) * dev ε (E q)) =
      if p = q then ε * (1 - ε) else 0 := by
  have h : ∀ E : P → Bool, weight ε E * (dev ε (E p) * dev ε (E q)) =
      ∏ r, ((if E r then ε else 1 - ε) * (if r = p then dev ε (E r) else 1) *
        (if r = q then dev ε (E r) else 1)) := by
    intro E
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp [weight, mul_assoc]
  rw [Fintype.sum_congr _ _ h, sum_prod (fun r b => (if b then ε else 1 - ε) *
    (if r = p then dev ε b else 1) * (if r = q then dev ε b else 1))]
  by_cases hpq : p = q
  · subst hpq
    have hite : (if p = p then ε * (1 - ε) else 0) = ε * (1 - ε) := by simp
    rw [hite, Finset.prod_eq_single p (fun r _ hr => by simp [hr]) (by simp)]
    simp [dev]
    ring
  · have hite : (if p = q then ε * (1 - ε) else 0) = 0 := by simp [hpq]
    rw [hite]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hpq, dev]; ring)

/-- **The variance of the number of erasures** is `ε (1 - ε) N`. -/
theorem sum_weight_sq (ε : ℝ) :
    ∑ E : P → Bool, weight ε E * ((erased E : ℝ) - ε * Fintype.card P) ^ 2 =
      ε * (1 - ε) * Fintype.card P := by
  simp_rw [erased_sub, sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (P → Bool))) (t := (univ : Finset P))]
  simp_rw [sum_weight_dev_mul]
  simp [Finset.sum_ite_eq, Finset.card_univ, mul_comm]

/-- **Chebyshev**: at most `t < ε N` erasures occur with probability at most
`ε (1 - ε) N / (ε N - t)²`. -/
theorem prob_erased_le {ε t : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ht : t < ε * Fintype.card P) :
    ∑ E : P → Bool, weight ε E * (if (erased E : ℝ) ≤ t then 1 else 0) ≤
      ε * (1 - ε) * Fintype.card P / (ε * Fintype.card P - t) ^ 2 := by
  have hpos : 0 < (ε * Fintype.card P - t) ^ 2 := by
    have : 0 < ε * Fintype.card P - t := by linarith
    positivity
  have hv := sum_weight_sq (P := P) ε
  rw [le_div_iff₀ hpos, ← hv, Finset.sum_mul]
  refine Finset.sum_le_sum fun E _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 h1 E)
  split_ifs with h
  · rw [one_mul]
    have : ε * Fintype.card P - t ≤ ε * Fintype.card P - erased E := by linarith
    nlinarith
  · rw [zero_mul]; positivity

omit [DecidableEq P] in
/-- **Counting**: messages determined by their unerased symbols number at most
`q^{N - #erased}`. -/
theorem card_le_of_injOn {α M : Type*} [Fintype α] (f : M → P → α)
    (D : Finset M) (E : P → Bool)
    (h : Set.InjOn (fun m (p : {p // E p = false}) => f m p) D) :
    #D ≤ Fintype.card α ^ (Fintype.card P - erased E) := by
  classical
  have hcard : Fintype.card {p // E p = false} = Fintype.card P - erased E := by
    rw [Fintype.card_subtype, erased]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset P)) (fun p => E p = true)
    rw [Finset.card_univ] at this
    have heq : ({p | ¬ E p = true} : Finset P) = ({p | E p = false} : Finset P) := by
      ext; simp
    rw [heq] at this
    omega
  rw [← Finset.card_image_of_injOn h, ← hcard, ← Fintype.card_fun]
  exact Finset.card_le_univ _

open scoped Classical in
/-- **The converse coding theorem.** If `q^k ≤ |D|` with `k ≥ R N` and `R > 1 - ε`, the messages
are determined by the unerased symbols with probability at most
`ε (1 - ε) / ((ε - (1 - R))² N)`. -/
theorem prob_injOn_le {α M : Type*} [Fintype α] (hq : 2 ≤ Fintype.card α)
    (f : M → P → α) (D : Finset M) {k : ℕ} (hk : Fintype.card α ^ k ≤ #D) {ε R : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hR : 1 - ε < R) (hkR : R * Fintype.card P ≤ k)
    (hP : 0 < Fintype.card P) :
    ∑ E : P → Bool, weight ε E *
        (if Set.InjOn (fun m (p : {p // E p = false}) => f m p) D then 1 else 0) ≤
      ε * (1 - ε) / ((ε - (1 - R)) ^ 2 * Fintype.card P) := by
  classical
  have hN0 : (0 : ℝ) < Fintype.card P := by exact_mod_cast hP
  set N : ℝ := (Fintype.card P : ℝ)
  have hN : 0 < N := hN0
  have ht : (1 - R) * N < ε * N := by nlinarith
  refine le_trans (Finset.sum_le_sum fun E _ => ?_) ((prob_erased_le h0 h1 ht).trans (le_of_eq ?_))
  · refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg h0 h1 E)
    split_ifs with hinj hle hle
    · exact le_rfl
    · exfalso
      apply hle
      have hc := (hk.trans (card_le_of_injOn f D E hinj))
      have hkN : k ≤ Fintype.card P - erased E :=
        (Nat.pow_le_pow_iff_right (by omega)).1 hc
      have herN : erased E ≤ Fintype.card P := by
        rw [erased]; exact (Finset.card_le_univ _).trans_eq Finset.card_univ
      have : (erased E : ℝ) ≤ N - k := by
        have : erased E ≤ Fintype.card P - k := by omega
        have h' : ((Fintype.card P - k : ℕ) : ℝ) = N - k := by
          rw [Nat.cast_sub (by omega)]
        rw [← h']; exact_mod_cast this
      linarith
    · norm_num
    · exact le_rfl
  · have hε : 0 < ε - (1 - R) := by linarith
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring

end BEC

namespace PolarBEC

open scoped Classical in
/-- **Polar codes cannot beat capacity.** An information set of size at least `R 2^n` with
`R > 1 - ε` has all its bits determined with probability at most
`ε (1 - ε) / ((ε - (1 - R))² 2^n)`. -/
theorem prob_good_le {ε R : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hR : 1 - ε < R) {n : ℕ}
    (A : Finset (Fin n → Bool)) (hA : R * 2 ^ n ≤ #A) :
    ∑ E : (Fin n → Bool) → Bool, weight ε E * (if ∀ w ∈ A, ¬ Bad n E w then 1 else 0) ≤
      ε * (1 - ε) / ((ε - (1 - R)) ^ 2 * 2 ^ n) := by
  -- the data words supported on `A`
  set D : Finset ((Fin n → Bool) → F2) := univ.filter fun u => ∀ v ∉ A, u v = 0
  have hD : 2 ^ #A ≤ #D := by
    have : #D = 2 ^ #A := by
      have hbij : #D = Fintype.card (A → F2) := by
        refine Finset.card_bij' (fun u _ => fun a : A => u a)
          (fun g _ => fun v => if h : v ∈ A then g ⟨v, h⟩ else 0) (by simp) ?_ ?_ ?_
        · intro g _
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hv; simp [hv]
        · intro u hu
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          funext v
          by_cases hv : v ∈ A
          · simp [hv]
          · simp [hv, hu v hv]
        · intro g _
          funext a
          simp
      rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    rw [this]
  have hcardP : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hP : 0 < Fintype.card (Fin n → Bool) := Fintype.card_pos
  have hconv := BEC.prob_injOn_le (α := F2) (by simp) (enc n) D hD (k := #A) h0 h1 hR
    (by rw [hcardP]; exact_mod_cast hA) hP
  have hcast : ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) = 2 ^ n := by
    rw [hcardP]; push_cast; ring
  rw [hcast] at hconv
  refine le_trans (Finset.sum_le_sum fun E _ => ?_) hconv
  change BEC.weight ε E * _ ≤ _
  refine mul_le_mul_of_nonneg_left ?_ (BEC.weight_nonneg h0 h1 E)
  by_cases hgood : ∀ w ∈ A, ¬ Bad n E w
  · have hinj : Set.InjOn (fun m (p : {p // E p = false}) => enc n m p) D := by
      intro u hu u' hu' h
      simp only [D, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
      exact eq_of_not_bad hgood hu hu' fun p hp => congrFun h ⟨p, hp⟩
    rw [ite_eq_left hgood, ite_eq_left hinj]
  · rw [ite_eq_right hgood]
    split_ifs <;> norm_num

end PolarBEC
