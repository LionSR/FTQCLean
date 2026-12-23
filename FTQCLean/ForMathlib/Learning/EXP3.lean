/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-!
# EXP3: adversarial multi-armed bandits

In each round `t` a learner picks an arm `Iₜ ∈ K` at random and observes only the loss
`ℓₜ(Iₜ) ∈ [0, 1]` of that arm. The losses are fixed in advance by an oblivious adversary.
EXP3 (Auer, Cesa-Bianchi, Freund and Schapire) runs exponential weights on the
importance-weighted estimates `ℓ̂ₜ(i) = ℓₜ(i) 1[Iₜ = i] / pₜ(i)`.

**Theorem** (`EXP3.regret_le`). For every arm `j`,
`E[∑ₜ ℓₜ(Iₜ)] ≤ ∑ₜ ℓₜ(j) + log|K|/η + η T |K| / 2`.
With `η = √(2 log|K| / (T|K|))` the expected regret is at most `√(2 T |K| log|K|)`
(`EXP3.regret_le_sqrt`).

## Formalization of adaptive randomness

A policy `π : List K → K → ℝ` maps the history (most recent arm first) to a distribution over
the next arm. `Bandit.acc π n g h` is the expected value of `∑ g(state, action)` over `n` rounds
starting from history `h`. It satisfies the tower property by definition. The two facts used:

* `Bandit.ev_telescope`: a function of the state changes in expectation by the sum of its
  per-round increments;
* `Bandit.acc_mono_avg`: `acc` depends on the round function `g` only through its one-step
  conditional means `∑ₐ π h a · g h a`.

Pathwise, the potential `Φ = log ∑ᵢ exp(-η L̂ᵢ)` changes by at most
`-η ℓₜ(Iₜ) + η²/2 · ℓₜ(Iₜ)²/pₜ(Iₜ)`.
Its conditional means are `-η E[ℓₜ(Iₜ)]` and at most `η²|K|/2`. Also
`E[ℓ̂ₜ(j) | past] = ℓₜ(j)`.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The nonstochastic multiarmed bandit
  problem*, SIAM J. Comput. 32 (2002).
* S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic multi-armed
  bandit problems*, Found. Trends Mach. Learn. 5 (2012), §3.
-/

open Finset Real

namespace Bandit

variable {K : Type*} [Fintype K] (π : List K → K → ℝ)

/-- Expected value of a function of the final history, `n` rounds from history `h`. -/
def ev : ℕ → (List K → ℝ) → List K → ℝ
  | 0, F, h => F h
  | n + 1, F, h => ∑ a, π h a * ev n F (a :: h)

/-- Expected cumulative value of the round function `g`, over `n` rounds from history `h`. -/
def acc : ℕ → (List K → K → ℝ) → List K → ℝ
  | 0, _, _ => 0
  | n + 1, g, h => ∑ a, π h a * (g h a + acc n g (a :: h))

variable {π}

theorem ev_mono (hπ0 : ∀ h a, 0 ≤ π h a) {F G : List K → ℝ} (hFG : ∀ h, F h ≤ G h) :
    ∀ n h, ev π n F h ≤ ev π n G h
  | 0, h => hFG h
  | n + 1, h => sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (ev_mono hπ0 hFG n (a :: h)) (hπ0 h a)

theorem ev_smul (c : ℝ) (F : List K → ℝ) :
    ∀ n h, ev π n (fun h => c * F h) h = c * ev π n F h
  | 0, _ => rfl
  | n + 1, h => by
    simp only [ev, ev_smul c F n, mul_sum]
    exact sum_congr rfl fun a _ => by ring

/-- **Telescoping**: `E[Φ(final)] = Φ(h) + E[∑ increments of Φ]`. -/
theorem ev_telescope (hπ1 : ∀ h, ∑ a, π h a = 1) (Φ : List K → ℝ) :
    ∀ n h, ev π n Φ h = Φ h + acc π n (fun h a => Φ (a :: h) - Φ h) h
  | 0, h => by simp [ev, acc]
  | n + 1, h => by
    simp only [ev, acc, ev_telescope hπ1 Φ n, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, ← sum_mul, hπ1, one_mul]
    ring

/-- `acc` is monotone in the one-step conditional means of the round function. -/
theorem acc_mono_avg (hπ0 : ∀ h a, 0 ≤ π h a) {g g' : List K → K → ℝ}
    (hg : ∀ h, ∑ a, π h a * g h a ≤ ∑ a, π h a * g' h a) :
    ∀ n h, acc π n g h ≤ acc π n g' h
  | 0, _ => le_rfl
  | n + 1, h => by
    simp only [acc, mul_add, sum_add_distrib]
    exact add_le_add (hg h) (sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (acc_mono_avg hπ0 hg n (a :: h)) (hπ0 h a))

theorem acc_eq_avg (hπ0 : ∀ h a, 0 ≤ π h a) {g g' : List K → K → ℝ}
    (hg : ∀ h, ∑ a, π h a * g h a = ∑ a, π h a * g' h a) (n : ℕ) (h : List K) :
    acc π n g h = acc π n g' h :=
  le_antisymm (acc_mono_avg hπ0 (fun h => (hg h).le) n h)
    (acc_mono_avg hπ0 (fun h => (hg h).ge) n h)

theorem acc_mono (hπ0 : ∀ h a, 0 ≤ π h a) {g g' : List K → K → ℝ}
    (hg : ∀ h a, g h a ≤ g' h a) (n : ℕ) (h : List K) : acc π n g h ≤ acc π n g' h :=
  acc_mono_avg hπ0 (fun h => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hg h a) (hπ0 h a)) n h

theorem acc_linear (c d : ℝ) (g g' : List K → K → ℝ) :
    ∀ n h, acc π n (fun h a => c * g h a + d * g' h a) h = c * acc π n g h + d * acc π n g' h
  | 0, _ => by simp [acc]
  | n + 1, h => by
    simp only [acc, acc_linear c d g g' n, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring

/-- A round function depending only on the round index sums deterministically. -/
theorem acc_time (hπ1 : ∀ h, ∑ a, π h a = 1) (c : ℕ → ℝ) :
    ∀ n h, acc π n (fun h _ => c h.length) h = ∑ k ∈ range n, c (h.length + k)
  | 0, _ => by simp [acc]
  | n + 1, h => by
    simp only [acc, acc_time hπ1 c n, List.length_cons, ← sum_mul, hπ1, one_mul]
    rw [sum_range_succ', add_zero, add_comm]
    exact congrArg₂ _ (sum_congr rfl fun k _ => by rw [add_assoc, add_comm 1 k]) rfl

end Bandit

namespace EXP3

variable {K : Type*} [Fintype K] [DecidableEq K] (η : ℝ) (ℓ : ℕ → K → ℝ)

/-- Cumulative importance-weighted loss estimates after the history `h`. -/
noncomputable def Lhat : List K → K → ℝ
  | [] => fun _ => 0
  | a :: h => fun i => Lhat h i +
      if a = i then ℓ h.length i / (exp (-η * Lhat h i) / ∑ k, exp (-η * Lhat h k)) else 0

/-- EXP3's sampling distribution after the history `h`. -/
noncomputable def prob (h : List K) (i : K) : ℝ :=
  exp (-η * Lhat η ℓ h i) / ∑ k, exp (-η * Lhat η ℓ h k)

/-- The importance-weighted estimate of `ℓₜ(i)` when arm `a` is pulled. -/
noncomputable def est (h : List K) (a i : K) : ℝ :=
  if a = i then ℓ h.length i / prob η ℓ h i else 0

theorem Lhat_cons (h : List K) (a i : K) :
    Lhat η ℓ (a :: h) i = Lhat η ℓ h i + est η ℓ h a i := rfl

/-- The potential `log ∑ᵢ exp(-η L̂ᵢ)`. -/
noncomputable def Φ (h : List K) : ℝ := log (∑ k, exp (-η * Lhat η ℓ h k))

variable {η ℓ}

theorem sum_exp_pos [Nonempty K] (h : List K) : 0 < ∑ k, exp (-η * Lhat η ℓ h k) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem prob_pos [Nonempty K] (h : List K) (i : K) : 0 < prob η ℓ h i :=
  div_pos (exp_pos _) (sum_exp_pos h)

theorem sum_prob [Nonempty K] (h : List K) : ∑ i, prob η ℓ h i = 1 := by
  simp only [prob, ← sum_div]
  exact div_self (sum_exp_pos h).ne'

theorem est_nonneg [Nonempty K] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (h : List K) (a i : K) :
    0 ≤ est η ℓ h a i := by
  unfold est
  split_ifs
  · exact div_nonneg (hℓ _ _).1 (prob_pos h i).le
  · exact le_rfl

/-- `e^{-x} ≤ 1 - x + x²/2` for `x ≥ 0`. -/
theorem exp_neg_le {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := quadratic_le_exp_of_nonneg hx
  have h2 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  calc (1 : ℝ) ≤ (1 + x + x ^ 2 / 2) * (1 - x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ exp x * (1 - x + x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (by nlinarith [sq_nonneg (x - 1)])
    _ = (1 - x + x ^ 2 / 2) * exp x := mul_comm _ _

theorem sum_prob_est [Nonempty K] (h : List K) (a : K) :
    ∑ i, prob η ℓ h i * est η ℓ h a i = ℓ h.length a := by
  simp only [est, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  exact mul_div_cancel₀ _ (prob_pos h a).ne'

theorem sum_prob_est_sq [Nonempty K] (h : List K) (a : K) :
    ∑ i, prob η ℓ h i * est η ℓ h a i ^ 2 = ℓ h.length a ^ 2 / prob η ℓ h a := by
  simp only [est, ite_pow, mul_ite, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have := (prob_pos (η := η) (ℓ := ℓ) h a).ne'
  field_simp

/-- Pathwise increment bound for the potential. -/
theorem Φ_cons_sub_le [Nonempty K] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (hη : 0 ≤ η)
    (h : List K) (a : K) :
    Φ η ℓ (a :: h) - Φ η ℓ h ≤
      -η * ℓ h.length a + η ^ 2 / 2 * (ℓ h.length a ^ 2 / prob η ℓ h a) := by
  have hS := sum_exp_pos (η := η) (ℓ := ℓ) h
  have hratio : (∑ k, exp (-η * Lhat η ℓ (a :: h) k)) / ∑ k, exp (-η * Lhat η ℓ h k) =
      ∑ i, prob η ℓ h i * exp (-η * est η ℓ h a i) := by
    simp only [Lhat_cons, mul_add, exp_add, prob, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have hpos : 0 < ∑ i, prob η ℓ h i * exp (-η * est η ℓ h a i) :=
    sum_pos (fun i _ => mul_pos (prob_pos h i) (exp_pos _)) univ_nonempty
  have hle : ∑ i, prob η ℓ h i * exp (-η * est η ℓ h a i) ≤
      1 - η * ℓ h.length a + η ^ 2 / 2 * (ℓ h.length a ^ 2 / prob η ℓ h a) := by
    calc ∑ i, prob η ℓ h i * exp (-η * est η ℓ h a i)
        ≤ ∑ i, prob η ℓ h i *
            (1 - η * est η ℓ h a i + (η * est η ℓ h a i) ^ 2 / 2) := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (prob_pos h i).le
          rw [neg_mul]
          exact exp_neg_le (mul_nonneg hη (est_nonneg hℓ h a i))
      _ = ∑ i, prob η ℓ h i - η * ∑ i, prob η ℓ h i * est η ℓ h a i +
            η ^ 2 / 2 * ∑ i, prob η ℓ h i * est η ℓ h a i ^ 2 := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_prob, sum_prob_est, sum_prob_est_sq]
  unfold Φ
  rw [← log_div (sum_exp_pos _).ne' hS.ne', hratio]
  linarith [log_le_sub_one_of_pos hpos]

theorem neg_mul_Lhat_le_Φ [Nonempty K] (h : List K) (j : K) : -η * Lhat η ℓ h j ≤ Φ η ℓ h := by
  rw [Φ, ← log_exp (-η * Lhat η ℓ h j)]
  exact log_le_log (exp_pos _) (single_le_sum (f := fun k => exp (-η * Lhat η ℓ h k))
    (fun k _ => (exp_pos _).le) (mem_univ j))

theorem Φ_nil : Φ η ℓ ([] : List K) = log (Fintype.card K) := by
  simp [Φ, Lhat]

/-- **EXP3 regret bound**: for every arm `j`, the expected loss of EXP3 over `T` rounds is at
most `∑ₜ ℓₜ(j) + log|K|/η + η T |K|/2`. Here `Bandit.acc (prob η ℓ) T (fun h a ↦ ℓ h.length a) []`
is the expected total loss `E[∑ₜ ℓₜ(Iₜ)]`. -/
theorem regret_le [Nonempty K] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (hη : 0 < η) (T : ℕ)
    (j : K) :
    Bandit.acc (prob η ℓ) T (fun h a => ℓ h.length a) [] ≤
      ∑ t ∈ range T, ℓ t j + log (Fintype.card K) / η + η * T * Fintype.card K / 2 := by
  have hπ0 : ∀ h a, 0 ≤ prob η ℓ h a := fun h a => (prob_pos h a).le
  have hπ1 : ∀ h, ∑ a, prob η ℓ h a = 1 := sum_prob
  set Alg := Bandit.acc (prob η ℓ) T (fun h a => ℓ h.length a) []
  -- upper bound on the expected final potential
  have hup : Bandit.ev (prob η ℓ) T (Φ η ℓ) [] ≤
      log (Fintype.card K) - η * Alg + η ^ 2 / 2 * (T * Fintype.card K) := by
    rw [Bandit.ev_telescope hπ1, Φ_nil]
    have h1 := Bandit.acc_mono hπ0 (Φ_cons_sub_le hℓ hη.le) T []
    rw [Bandit.acc_linear (-η) (η ^ 2 / 2)] at h1
    have h2 : Bandit.acc (prob η ℓ) T (fun h a => ℓ h.length a ^ 2 / prob η ℓ h a) [] ≤
        Bandit.acc (prob η ℓ) T (fun h _ => (Fintype.card K : ℝ)) [] := by
      refine Bandit.acc_mono_avg hπ0 (fun h => ?_) T []
      calc ∑ a, prob η ℓ h a * (ℓ h.length a ^ 2 / prob η ℓ h a) = ∑ a, ℓ h.length a ^ 2 :=
            sum_congr rfl fun a _ => mul_div_cancel₀ _ (prob_pos h a).ne'
        _ ≤ ∑ _a : K, (1 : ℝ) := sum_le_sum fun a _ => by
            nlinarith [hℓ h.length a]
        _ = ∑ a, prob η ℓ h a * Fintype.card K := by
            rw [← sum_mul, hπ1, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h3 := Bandit.acc_time hπ1 (fun _ => (Fintype.card K : ℝ)) T []
    simp only [sum_const, card_range, nsmul_eq_mul] at h3
    rw [h3] at h2
    nlinarith [sq_nonneg η]
  -- lower bound via any fixed arm
  have hlow : -η * ∑ t ∈ range T, ℓ t j ≤ Bandit.ev (prob η ℓ) T (Φ η ℓ) [] := by
    have hL : Bandit.ev (prob η ℓ) T (fun h => Lhat η ℓ h j) [] = ∑ t ∈ range T, ℓ t j := by
      rw [Bandit.ev_telescope hπ1]
      simp only [Lhat_cons, add_sub_cancel_left]
      rw [Bandit.acc_eq_avg hπ0 (g' := fun h _ => ℓ h.length j) (fun h => ?_),
        Bandit.acc_time hπ1 (fun t => ℓ t j)]
      · simp [Lhat]
      · simp only [est, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        rw [mul_div_cancel₀ _ (prob_pos h j).ne', ← sum_mul, hπ1, one_mul]
    rw [← hL, ← Bandit.ev_smul]
    exact Bandit.ev_mono hπ0 (fun h => neg_mul_Lhat_le_Φ h j) T []
  have key : η * Alg ≤ η * (∑ t ∈ range T, ℓ t j + log (Fintype.card K) / η +
      η * T * Fintype.card K / 2) := by
    have : η * (log (Fintype.card K) / η) = log (Fintype.card K) := mul_div_cancel₀ _ hη.ne'
    nlinarith
  exact le_of_mul_le_mul_left key hη

/-- **EXP3 with tuned learning rate**: expected regret at most `√(2 T |K| log|K|)`. -/
theorem regret_le_sqrt [Nonempty K] (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1)
    (hK : 1 < Fintype.card K) {T : ℕ} (hT : 0 < T) (j : K) :
    Bandit.acc (prob (√(2 * log (Fintype.card K) / (T * Fintype.card K))) ℓ) T
        (fun h a => ℓ h.length a) [] ≤
      ∑ t ∈ range T, ℓ t j + √(2 * T * Fintype.card K * log (Fintype.card K)) := by
  set a := log (Fintype.card K)
  set N : ℝ := (Fintype.card K : ℝ)
  have ha : 0 < a := log_pos (by exact_mod_cast hK)
  have hN : 0 < N := by positivity
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set η := √(2 * a / (T * N))
  have hη : 0 < η := sqrt_pos.2 (by positivity)
  have hη2 : η * η = 2 * a / (T * N) := mul_self_sqrt (by positivity)
  have hsum : a / η + η * T * N / 2 = η * T * N := by
    have h3 : η ^ 2 * T * N = 2 * a := by rw [sq, hη2]; field_simp
    field_simp
    linarith
  have hsq : η * T * N = √(2 * T * N * a) := by
    rw [eq_comm, sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    have : η * T * N * (η * T * N) = (η * η) * (T * N) * (T * N) := by ring
    rw [this, hη2]
    field_simp
  have := regret_le hℓ hη T j
  rw [add_assoc, hsum, hsq] at this
  exact this

end EXP3
