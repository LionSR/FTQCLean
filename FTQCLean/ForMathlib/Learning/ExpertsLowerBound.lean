/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.EXP3
import Mathlib.Data.Bool.Count

/-!
# A `√T` lower bound for prediction with expert advice

Hedge (`FTQCLean.ForMathlib.Learning.Hedge`) achieves regret `O(√(T log N))`. Here we show that
the `√T` rate cannot be improved, even with only two experts.

**Theorem** (`ExpertsLowerBound.exists_regret_ge`). Take two experts whose losses in each round
are `(1, 0)` or `(0, 1)`, and any (possibly randomized) online algorithm that puts probability
`p(history)` on expert 1. Then for every `T` there is a loss sequence of length `T` on which the
algorithm's expected regret is at least `√(T/12)`.

**Proof.** Choose the losses by fair coin flips. Whatever the algorithm does, its expected loss
in each round is `1/2`. The best expert's loss is `T/2 - |Sₜ|/2`, where `Sₜ` is a simple random
walk. So the expected regret is `E|Sₜ|/2`. The moments are `E Sₜ² = T` and
`E Sₜ⁴ = 3T² - 2T` (`ExpertsLowerBound.ev_c_sq`, `ExpertsLowerBound.ev_c_four`). The pointwise
inequality `|s| ≥ 3s²/(2a) - s⁴/(2a³)` with `a = √(3T)` gives `E|Sₜ| ≥ √(T/3)`. Finally, some
sequence does at least as well as the average (`Bandit.exists_ge_of_le_ev`).

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge (2006), §3.7.
-/

open Finset Real

namespace Bandit

variable {K : Type*} [Fintype K] {π : List K → K → ℝ}

theorem ev_linear (c d : ℝ) (F G : List K → ℝ) :
    ∀ n h, ev π n (fun x => c * F x + d * G x) h = c * ev π n F h + d * ev π n G h
  | 0, _ => rfl
  | n + 1, h => by
    simp only [ev, ev_linear c d F G n, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring

/-- A function of the history length only: every leaf of the `n`-round tree has length
`n + |h|`. -/
theorem ev_length (hπ1 : ∀ h, ∑ a, π h a = 1) (F : ℕ → ℝ) :
    ∀ n h, ev π n (fun x => F x.length) h = F (n + h.length)
  | 0, h => by simp [ev]
  | n + 1, h => by
    simp only [ev, ev_length hπ1 F n, List.length_cons, ← sum_mul, hπ1, one_mul]
    congr 1
    omega

/-- **Averaging**: some leaf does at least as well as the expectation. -/
theorem exists_ge_of_le_ev (hπ0 : ∀ h a, 0 ≤ π h a) (hπ1 : ∀ h, ∑ a, π h a = 1)
    (F : List K → ℝ) {c : ℝ} :
    ∀ n h, c ≤ ev π n F h → ∃ x : List K, x.length = n + h.length ∧ c ≤ F x
  | 0, h, hc => ⟨h, by simp, hc⟩
  | n + 1, h, hc => by
    by_contra hne
    have hlt : ∀ a, ev π n F (a :: h) < c := fun a => by
      by_contra hge
      obtain ⟨x, hx, hFx⟩ := exists_ge_of_le_ev hπ0 hπ1 F n (a :: h) (not_lt.1 hge)
      exact hne ⟨x, by simp only [hx, List.length_cons]; omega, hFx⟩
    obtain ⟨a, ha⟩ : ∃ a, 0 < π h a := by
      by_contra hall
      simp only [not_exists, not_lt] at hall
      have : ∑ a, π h a ≤ 0 := sum_nonpos fun a _ => hall a
      linarith [hπ1 h]
    have : ev π (n + 1) F h < c := by
      calc ev π (n + 1) F h = ∑ a, π h a * ev π n F (a :: h) := rfl
        _ < ∑ a, π h a * c :=
          sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hlt b).le (hπ0 h b))
            ⟨a, mem_univ a, mul_lt_mul_of_pos_left (hlt a) ha⟩
        _ = c := by rw [← sum_mul, hπ1, one_mul]
    linarith

end Bandit

namespace ExpertsLowerBound

/-- The uniform (fair coin) environment. -/
noncomputable def unif : List Bool → Bool → ℝ := fun _ _ => 1 / 2

theorem unif_nonneg : ∀ h a, 0 ≤ unif h a := fun _ _ => by norm_num [unif]

theorem sum_unif : ∀ h, ∑ a, unif h a = 1 := fun _ => by norm_num [unif]

/-- The random walk position: (#rounds where expert 1 lost) − (#rounds where expert 2 lost). -/
def c (h : List Bool) : ℝ := (h.count true : ℝ) - h.count false

theorem c_cons_true (h : List Bool) : c (true :: h) = c h + 1 := by
  simp only [c, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
  push_cast; ring

theorem c_cons_false (h : List Bool) : c (false :: h) = c h - 1 := by
  simp only [c, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
  push_cast; ring

theorem ev_unif_succ (F : List Bool → ℝ) (n : ℕ) (h : List Bool) :
    Bandit.ev unif (n + 1) F h =
      (Bandit.ev unif n F (true :: h) + Bandit.ev unif n F (false :: h)) / 2 := by
  simp only [Bandit.ev, Fintype.sum_bool, unif]
  ring

/-- Second moment of the walk. -/
theorem ev_c_sq : ∀ n h, Bandit.ev unif n (fun x => c x ^ 2) h = c h ^ 2 + n
  | 0, h => by simp [Bandit.ev]
  | n + 1, h => by
    rw [ev_unif_succ, ev_c_sq n, ev_c_sq n, c_cons_true, c_cons_false]
    push_cast; ring

/-- Fourth moment of the walk. -/
theorem ev_c_four : ∀ n h, Bandit.ev unif n (fun x => c x ^ 4) h =
    c h ^ 4 + 6 * n * c h ^ 2 + 3 * n ^ 2 - 2 * n
  | 0, h => by simp [Bandit.ev]
  | n + 1, h => by
    rw [ev_unif_succ, ev_c_four n, ev_c_four n, c_cons_true, c_cons_false]
    push_cast; ring

/-- `|s| ≥ 3s²/(2a) - s⁴/(2a³)` for `a > 0`. -/
theorem abs_ge {a : ℝ} (ha : 0 < a) (s : ℝ) :
    3 / (2 * a) * s ^ 2 + -(1 / (2 * a ^ 3)) * s ^ 4 ≤ |s| := by
  have hu : 0 ≤ |s| := abs_nonneg s
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hs4 : s ^ 4 = |s| ^ 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, ← sq_abs s]; ring
  rw [hs2, hs4]
  have key : 0 ≤ |s| * (|s| - a) ^ 2 * (|s| + 2 * a) := by positivity
  have h3 : (0 : ℝ) < 2 * a ^ 3 := by positivity
  rw [← sub_nonneg]
  have : |s| - (3 / (2 * a) * |s| ^ 2 + -(1 / (2 * a ^ 3)) * |s| ^ 4) =
      |s| * (|s| - a) ^ 2 * (|s| + 2 * a) / (2 * a ^ 3) := by
    field_simp; ring
  rw [this]
  positivity

/-- **Anti-concentration of the simple random walk**: `E|Sₙ| ≥ √(n/3)`. -/
theorem ev_abs_c_ge (n : ℕ) : √(n / 3) ≤ Bandit.ev unif n (fun x => |c x|) [] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Bandit.ev, c]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := √(3 * n)
  have ha : 0 < a := sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 3 * n := sq_sqrt (by positivity)
  have hmono := Bandit.ev_mono unif_nonneg (fun x => abs_ge ha (c x)) n []
  rw [Bandit.ev_linear, ev_c_sq, ev_c_four] at hmono
  simp only [c, List.count_nil, Nat.cast_zero, sub_self] at hmono
  refine le_trans ?_ hmono
  have hsq : √(n / 3 : ℝ) = n / a := by
    rw [eq_div_iff ha.ne', ← sqrt_mul (by positivity), show (n : ℝ) / 3 * (3 * n) = n ^ 2 by
      ring, sqrt_sq hn'.le]
  rw [hsq]
  have ha3 : a ^ 3 = 3 * n * a := by rw [pow_succ, ha2]
  rw [ha3]
  field_simp
  nlinarith

/-- The loss of expert 1 in a round with outcome `b`. -/
def l1 (b : Bool) : ℝ := if b then 1 else 0

/-- The loss of expert 2 in a round with outcome `b`. -/
def l2 (b : Bool) : ℝ := if b then 0 else 1

/-- The algorithm's expected cumulative loss along the sequence `x` (most recent first), when it
puts probability `p(history)` on expert 1. -/
def algLoss (p : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b :: h => algLoss p h + (p h * l1 b + (1 - p h) * l2 b)

/-- The regret along a sequence: algorithm loss minus the loss of the best expert. -/
noncomputable def regret (p : List Bool → ℝ) (x : List Bool) : ℝ :=
  algLoss p x - min (x.count true : ℝ) (x.count false)

theorem min_eq (x : List Bool) :
    min (x.count true : ℝ) (x.count false) = x.length / 2 - |c x| / 2 := by
  have hc : (x.count true : ℝ) + x.count false = x.length := by
    exact_mod_cast List.count_true_add_count_false x
  rw [← hc, c]
  rcases le_total (x.count true : ℝ) (x.count false) with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- Against fair coin-flip losses, every algorithm has expected regret at least `√(T/12)`. -/
theorem ev_regret_ge (p : List Bool → ℝ) (T : ℕ) :
    √(T / 12) ≤ Bandit.ev unif T (regret p) [] := by
  -- expected algorithm loss is `T/2`
  have halg : Bandit.ev unif T (algLoss p) [] = T / 2 := by
    rw [Bandit.ev_telescope sum_unif]
    simp only [algLoss, add_sub_cancel_left, zero_add]
    rw [Bandit.acc_eq_avg unif_nonneg (g' := fun h _ => (1 / 2 : ℝ)) (fun h => ?_),
      Bandit.acc_time sum_unif (fun _ => (1 / 2 : ℝ))]
    · simp only [sum_const, card_range, nsmul_eq_mul]; ring
    · simp only [Fintype.sum_bool, unif, l1, l2, ↓reduceIte, Bool.false_eq_true]; ring
  have hreg : regret p = fun x => 1 * algLoss p x + -1 * min (x.count true : ℝ) (x.count false) :=
    funext fun x => by simp only [regret]; ring
  have hmin : (fun x : List Bool => min (x.count true : ℝ) (x.count false)) =
      fun x => 1 * ((fun n : ℕ => (n : ℝ) / 2) x.length) + -(1 / 2) * |c x| :=
    funext fun x => by rw [min_eq]; ring
  rw [hreg, Bandit.ev_linear, halg, hmin, Bandit.ev_linear,
    Bandit.ev_length sum_unif (fun n : ℕ => (n : ℝ) / 2)]
  simp only [List.length_nil, add_zero]
  have h12 : √(T / 12 : ℝ) = √(T / 3) / 2 := by
    rw [show (T : ℝ) / 12 = (T / 3) / 4 by ring, sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have := ev_abs_c_ge T
  linarith

/-- **Lower bound for prediction with expert advice**: for every (randomized) algorithm and
every horizon `T` there is a loss sequence of length `T` on which the algorithm's expected
regret against the better of two experts is at least `√(T/12)`. -/
theorem exists_regret_ge (p : List Bool → ℝ) (T : ℕ) :
    ∃ x : List Bool, x.length = T ∧ √(T / 12) ≤ regret p x := by
  obtain ⟨x, hx, h⟩ := Bandit.exists_ge_of_le_ev unif_nonneg sum_unif (regret p) T []
    (ev_regret_ge p T)
  exact ⟨x, by simpa using hx, h⟩

end ExpertsLowerBound
