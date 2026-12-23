/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.EXP3
import FTQCLean.ForMathlib.Learning.Hedge
import FTQCLean.ForMathlib.Combinatorics.BoundedDifferences

/-!
# The Azuma–Hoeffding inequality for adaptive processes

We work with the game-tree expectation `Bandit.ev` of `FTQCLean.ForMathlib.Learning.EXP3`. A
policy `π` draws the next symbol given the history. A round function `g` with conditional mean
zero, `∑ₐ π h a · g h a = 0`, defines a martingale `M = Bandit.pathSum g` along the random
history.

* `Bandit.azuma_mgf`: if `|g h a| ≤ c(|h|)`, then
  `E e^{l M} ≤ e^{l M(h)} · e^{l² ∑ₖ c(k)²/2}`.
* `Bandit.azuma` (**Azuma–Hoeffding**): `P(M ≥ t) ≤ exp(-t²/(2 ∑ₖ c(k)²))` for `t ≥ 0`.

**Application** (`Bandit.hedge_high_prob`). When Hedge samples a single expert `Iₜ ∼ pₜ` in each
round, its realized loss `∑ₜ ℓₜ(Iₜ)` satisfies, for every expert `i`,
`P(∑ₜ ℓₜ(Iₜ) ≥ Lᵢ + 2√(T log N) + t) ≤ exp(-t²/(2T))`.
So the expected-regret guarantee also holds with high probability.

The per-step bound is Hoeffding's lemma, `BoundedDifferences.sum_exp_le`.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tôhoku Math. J. 19 (1967).
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge (2006), Lemma A.7.
-/

open Finset Real

namespace Bandit

variable {K : Type*} [Fintype K] {P : List K → K → ℝ}

/-- The path sum of a round function along a history (most recent symbol first). -/
def pathSum (g : List K → K → ℝ) : List K → ℝ
  | [] => 0
  | a :: h => pathSum g h + g h a

/-- **Azuma's moment generating function bound**. -/
theorem azuma_mgf (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {c : ℕ → ℝ}
    (hc : ∀ h a, |g h a| ≤ c h.length) (l : ℝ) :
    ∀ n h, ev P n (fun x => exp (l * pathSum g x)) h ≤
      exp (l * pathSum g h) * exp (l ^ 2 * (∑ k ∈ range n, c (h.length + k) ^ 2) / 2)
  | 0, h => by simp [ev]
  | n + 1, h => by
    set S := ∑ k ∈ range n, c (h.length + 1 + k) ^ 2
    have hIH : ∀ a, ev P n (fun x => exp (l * pathSum g x)) (a :: h) ≤
        exp (l * pathSum g h) * exp (l * g h a) * exp (l ^ 2 * S / 2) := fun a => by
      have := azuma_mgf hπ0 hπ1 hg0 hc l n (a :: h)
      simp only [pathSum, List.length_cons, mul_add, exp_add] at this
      exact this
    calc ev P (n + 1) (fun x => exp (l * pathSum g x)) h
        = ∑ a, P h a * ev P n (fun x => exp (l * pathSum g x)) (a :: h) := rfl
      _ ≤ ∑ a, P h a * (exp (l * pathSum g h) * exp (l * g h a) * exp (l ^ 2 * S / 2)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hIH a) (hπ0 h a)
      _ = exp (l * pathSum g h) * exp (l ^ 2 * S / 2) * ∑ a, P h a * exp (l * g h a) := by
          rw [mul_sum (s := univ)]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ exp (l * pathSum g h) * exp (l ^ 2 * S / 2) * exp (l ^ 2 * c h.length ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left
            (BoundedDifferences.sum_exp_le (hπ0 h) (hπ1 h) (hg0 h) (hc h) l) (by positivity)
      _ = _ := by
          rw [mul_assoc, ← exp_add, sum_range_succ', add_zero]
          congr 2
          have : ∑ k ∈ range n, c (h.length + (k + 1)) ^ 2 = S :=
            sum_congr rfl fun k _ => by rw [add_comm k 1, add_assoc]
          rw [this]
          ring

/-- **The Azuma–Hoeffding inequality**: a martingale with increments bounded by `c(k)` in round
`k` exceeds `t ≥ 0` after `n` rounds with probability at most `exp(-t²/(2 ∑ₖ c(k)²))`. -/
theorem azuma (hπ0 : ∀ h a, 0 ≤ P h a) (hπ1 : ∀ h, ∑ a, P h a = 1)
    {g : List K → K → ℝ} (hg0 : ∀ h, ∑ a, P h a * g h a = 0) {c : ℕ → ℝ}
    (hc : ∀ h a, |g h a| ≤ c h.length) (n : ℕ) (hS : 0 < ∑ k ∈ range n, c k ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ev P n (fun x => if t ≤ pathSum g x then 1 else 0) [] ≤
      exp (-t ^ 2 / (2 * ∑ k ∈ range n, c k ^ 2)) := by
  set S := ∑ k ∈ range n, c k ^ 2
  set l := t / S
  have hl : 0 ≤ l := div_nonneg ht hS.le
  have hpt : ∀ x, (if t ≤ pathSum g x then (1 : ℝ) else 0) ≤
      exp (-(l * t)) * exp (l * pathSum g x) := fun x => by
    rw [← exp_add]
    split_ifs with hx
    · exact one_le_exp (by nlinarith)
    · exact (exp_pos _).le
  refine (ev_mono hπ0 hpt n []).trans ?_
  rw [ev_smul]
  have hm := azuma_mgf hπ0 hπ1 hg0 hc l n []
  simp only [pathSum, mul_zero, exp_zero, one_mul, List.length_nil, zero_add] at hm
  calc exp (-(l * t)) * ev P n (fun x => exp (l * pathSum g x)) []
      ≤ exp (-(l * t)) * exp (l ^ 2 * S / 2) :=
        mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = exp (-t ^ 2 / (2 * S)) := by
        rw [← exp_add]
        congr 1
        simp only [l]
        field_simp
        ring

/-- **Hedge with sampled experts, with high probability**: if Hedge draws one expert per round
from its distribution, then for every expert `i` and every `t ≥ 0` the probability that the
realized loss exceeds `Lᵢ + 2√(T log N) + t` is at most `exp(-t²/(2T))`. -/
theorem hedge_high_prob {ι : Type*} [Fintype ι] [Nonempty ι] {ℓ : ℕ → ι → ℝ}
    (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (hN : 1 < Fintype.card ι) {T : ℕ}
    (hT : log (Fintype.card ι) ≤ T) (hT0 : 0 < T) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    ev (fun h a => Hedge.prob (√(log (Fintype.card ι) / T)) ℓ h.length a) T
      (fun x => if Hedge.cum ℓ T i + 2 * √(T * log (Fintype.card ι)) + t ≤
        pathSum (fun h a => ℓ h.length a) x then 1 else 0) [] ≤ exp (-t ^ 2 / (2 * T)) := by
  set η := √(log (Fintype.card ι) / T)
  set P : List ι → ι → ℝ := fun h a => Hedge.prob η ℓ h.length a
  have hπ0 : ∀ h a, 0 ≤ P h a := fun h a =>
    div_nonneg (exp_pos _).le (Hedge.tot_pos _).le
  have hπ1 : ∀ h, ∑ a, P h a = 1 := fun h => Hedge.sum_prob _
  set g : List ι → ι → ℝ := fun h a => ℓ h.length a - Hedge.roundLoss η ℓ h.length
  have hg0 : ∀ h, ∑ a, P h a * g h a = 0 := fun h => by
    simp only [g, P, mul_sub, sum_sub_distrib, ← sum_mul, Hedge.sum_prob, one_mul,
      Hedge.roundLoss]
    ring
  have hc : ∀ h a, |g h a| ≤ (fun _ => (1 : ℝ)) h.length := fun h a => by
    have h1 := hℓ h.length a
    have h2 := Hedge.roundLoss_nonneg (η := η) hℓ h.length
    have h3 := Hedge.roundLoss_le_one (η := η) hℓ h.length
    simp only [g]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  -- the martingale is realized loss minus Hedge's expected loss
  have hM : ∀ x : List ι, pathSum g x =
      pathSum (fun h a => ℓ h.length a) x - Hedge.alg η ℓ x.length := by
    intro x
    induction x with
    | nil => simp [pathSum, Hedge.alg]
    | cons a h ih =>
      simp only [pathSum, ih, List.length_cons, Hedge.alg, sum_range_succ, g]
      ring
  have hreg := Hedge.regret_le_sqrt hℓ hN hT i
  have hle : ∀ x : List ι, x.length = T →
      ((if Hedge.cum ℓ T i + 2 * √(T * log (Fintype.card ι)) + t ≤
        pathSum (fun h a => ℓ h.length a) x then (1 : ℝ) else 0) ≤
        if t ≤ pathSum g x then 1 else 0) := by
    intro x hx
    split_ifs with h1 h2 <;> try norm_num
    exact h2 (by rw [hM, hx]; linarith)
  -- restrict the indicator comparison to histories of length `T`
  have hmono : ∀ m h, m + h.length = T →
      ev P m (fun x => if Hedge.cum ℓ T i + 2 * √(T * log (Fintype.card ι)) + t ≤
        pathSum (fun h a => ℓ h.length a) x then 1 else 0) h ≤
      ev P m (fun x => if t ≤ pathSum g x then 1 else 0) h := by
    intro m
    induction m with
    | zero => intro h hh; exact hle h (by simpa using hh)
    | succ m ih =>
      intro h hh
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (ih (a :: h) (by simp only [List.length_cons]; omega)) (hπ0 h a)
  refine (hmono T [] (by simp)).trans ?_
  have hS : ∑ k ∈ range T, (fun _ => (1 : ℝ)) k ^ 2 = T := by simp
  have := azuma hπ0 hπ1 hg0 hc T (by rw [hS]; exact_mod_cast hT0) ht
  rwa [hS] at this

end Bandit
