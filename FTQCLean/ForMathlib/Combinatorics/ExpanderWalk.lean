/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Basic

/-!
# The hitting property of expander walks

Let `A : Matrix V V ℝ` be the transition matrix of a random walk on a finite set `V` with
`n = |V|` (rows sum to `1`), and suppose `A` is a spectral expander in the sense that
`‖A y‖ ≤ β ‖y‖` for every `y ⊥ 𝟙` (`∑ y = 0`), where `‖·‖` is the Euclidean norm.
For `B ⊆ V` with density `μ = |B| / n`, let `ExpanderWalk.stay A B t v` be the probability
that the walk started at `v` stays inside `B` at times `0, 1, …, t`; it satisfies the first-step
recursion `stay (k+1) v = 𝟙_B(v) ∑_w A v w · stay k w`.

* `ExpanderWalk.key`: for `x` supported on `B`, `‖𝟙_B · A x‖ ≤ (μ + β) ‖x‖`. Decompose
  `x = c 𝟙 + y` with `y ⊥ 𝟙`; the constant part contributes `|c| √|B| ≤ μ ‖x‖` (Cauchy–Schwarz)
  and the orthogonal part at most `β ‖y‖ ≤ β ‖x‖`.

**Theorem** (`ExpanderWalk.hitting`; Ajtai–Komlós–Szemerédi 1987, Alon–Feige–Wigderson–
Zuckerman 1995). For a uniformly random start,
`Pr[X₀, …, X_t ∈ B] = (1/n) ∑_v stay t v ≤ μ (μ + β)^t`.

This is the derandomization lemma behind error reduction with `O(t)` extra random bits and
behind Ta-Shma style expander-walk codes.

## References

* M. Ajtai, J. Komlós, E. Szemerédi, *Deterministic simulation in LOGSPACE*, STOC 1987.
* N. Alon, U. Feige, A. Wigderson, D. Zuckerman, *Derandomized graph products*,
  Comput. Complexity 5 (1995).
* S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their applications*, Bull. AMS 43
  (2006), Thm. 3.6.
-/

open Finset Real

namespace ExpanderWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Squared Euclidean norm. -/
def nsq (x : V → ℝ) : ℝ := ∑ v, x v ^ 2

/-- Euclidean norm. -/
noncomputable def N (x : V → ℝ) : ℝ := √(nsq x)

/-- The action of a matrix on a vector. -/
def op (A : Matrix V V ℝ) (x : V → ℝ) : V → ℝ := fun v => ∑ w, A v w * x w

/-- Restriction (zeroing out) to `B`. -/
def restrict (B : Finset V) (x : V → ℝ) : V → ℝ := fun v => if v ∈ B then x v else 0

/-- Indicator vector of `B`. -/
def ind (B : Finset V) : V → ℝ := restrict B fun _ => 1

omit [DecidableEq V] in
theorem nsq_nonneg (x : V → ℝ) : 0 ≤ nsq x := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
theorem N_nonneg (x : V → ℝ) : 0 ≤ N x := sqrt_nonneg _

omit [DecidableEq V] in
/-- Cauchy–Schwarz in the form used here. -/
theorem sum_mul_le (a b : V → ℝ) : ∑ v, a v * b v ≤ N a * N b :=
  Real.sum_mul_le_sqrt_mul_sqrt univ a b

omit [DecidableEq V] in
/-- Triangle inequality. -/
theorem N_add_le (a b : V → ℝ) : N (a + b) ≤ N a + N b := by
  have hcs := sum_mul_le a b
  have e : nsq (a + b) = nsq a + 2 * ∑ v, a v * b v + nsq b := by
    simp only [nsq, Pi.add_apply, add_sq, sum_add_distrib, mul_sum, mul_assoc]
  have ha : N a ^ 2 = nsq a := sq_sqrt (nsq_nonneg a)
  have hb : N b ^ 2 = nsq b := sq_sqrt (nsq_nonneg b)
  calc N (a + b) = √(nsq (a + b)) := rfl
    _ ≤ √((N a + N b) ^ 2) := sqrt_le_sqrt (by rw [e]; nlinarith [hcs, ha, hb])
    _ = N a + N b := sqrt_sq (add_nonneg (N_nonneg a) (N_nonneg b))

theorem N_restrict_le (B : Finset V) (x : V → ℝ) : N (restrict B x) ≤ N x := by
  refine sqrt_le_sqrt (sum_le_sum fun v _ => ?_)
  by_cases hv : v ∈ B
  · simp only [restrict, hv, ↓reduceIte, le_refl]
  · have h0 : restrict B x v = 0 := by simp [restrict, hv]
    rw [h0, sq, mul_zero]; exact sq_nonneg _

theorem N_restrict_const (B : Finset V) (c : ℝ) :
    N (restrict B fun _ => c) = |c| * √(#B : ℝ) := by
  have h : ∀ v, (restrict B (fun _ => c) v) ^ 2 = if v ∈ B then c ^ 2 else 0 := by
    intro v; by_cases hv : v ∈ B <;> simp [restrict, hv]
  have e : nsq (restrict B fun _ => c) = #B * c ^ 2 := by
    simp only [nsq, h, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rw [N, e, sqrt_mul (Nat.cast_nonneg _), sqrt_sq_eq_abs, mul_comm]

theorem N_ind (B : Finset V) : N (ind B) = √(#B : ℝ) := by
  rw [ind, N_restrict_const, abs_one, one_mul]

omit [DecidableEq V] in
/-- For `x` supported on `B`: `|∑ x| ≤ √|B| ‖x‖`. -/
theorem abs_sum_le (B : Finset V) (x : V → ℝ) (hx : ∀ v, v ∉ B → x v = 0) :
    |∑ v, x v| ≤ √(#B : ℝ) * N x := by
  classical
  have e : ∑ v, x v = ∑ v, ind B v * x v := sum_congr rfl fun v _ => by
    by_cases hv : v ∈ B <;> simp [ind, restrict, hv, hx]
  have h1 := sum_mul_le (ind B) x
  have h2 : ∑ v, ind B v * (-x v) ≤ N (ind B) * N x := by
    have := Real.sum_mul_le_sqrt_mul_sqrt univ (ind B) (fun v => -x v)
    simpa only [neg_sq, N, nsq] using this
  simp only [mul_neg, sum_neg_distrib] at h2
  rw [N_ind] at h1 h2
  rw [e, abs_le]; constructor <;> linarith

variable (A : Matrix V V ℝ) (B : Finset V) {β : ℝ}

/-- **One step**: for `x` supported on `B`, `‖𝟙_B · A x‖ ≤ (μ + β) ‖x‖`. -/
theorem key [Nonempty V] (hrow : ∀ v, ∑ w, A v w = 1)
    (hβ : ∀ y : V → ℝ, ∑ v, y v = 0 → N (op A y) ≤ β * N y) (hβ0 : 0 ≤ β)
    (x : V → ℝ) (hx : ∀ v, v ∉ B → x v = 0) :
    N (restrict B (op A x)) ≤ ((#B : ℝ) / Fintype.card V + β) * N x := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (Fintype.card V : ℝ) * c = ∑ v, x v :=
    ⟨(∑ v, x v) / Fintype.card V, mul_div_cancel₀ _ hn.ne'⟩
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, ∀ v, x v = y v + c := ⟨fun v => x v - c, fun v => by ring⟩
  have hysum : ∑ v, y v = 0 := by
    have : ∑ v, x v = ∑ v, y v + (Fintype.card V : ℝ) * c := by
      simp only [hy, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith
  have hop : restrict B (op A x) = restrict B (fun _ => c) + restrict B (op A y) := by
    funext v
    by_cases hv : v ∈ B
    · simp only [restrict, op, Pi.add_apply, hv, ↓reduceIte, hy, mul_add, sum_add_distrib,
        ← sum_mul, hrow, one_mul]
      ring
    · simp only [restrict, Pi.add_apply, hv, ↓reduceIte, add_zero]
  -- `‖y‖ ≤ ‖x‖`
  have hyx : N y ≤ N x := by
    refine sqrt_le_sqrt ?_
    have e : nsq x = ∑ v, (y v ^ 2 + 2 * c * y v + c ^ 2) :=
      sum_congr rfl fun v _ => by rw [hy]; ring
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hysum, sum_const, card_univ,
      nsmul_eq_mul] at e
    change nsq x = nsq y + _ + _ at e
    have : 0 ≤ (Fintype.card V : ℝ) * c ^ 2 := by positivity
    linarith
  -- the constant part
  have hconst : |c| * √(#B : ℝ) ≤ (#B : ℝ) / Fintype.card V * N x := by
    have habs := abs_sum_le B x hx
    have hnc : (Fintype.card V : ℝ) * |c| = |∑ v, x v| := by
      rw [← hc, abs_mul, abs_of_pos hn]
    have hB : √(#B : ℝ) * √(#B : ℝ) = #B := mul_self_sqrt (Nat.cast_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hn]
    calc |c| * √(#B : ℝ) * Fintype.card V = √(#B : ℝ) * |∑ v, x v| := by rw [← hnc]; ring
      _ ≤ √(#B : ℝ) * (√(#B : ℝ) * N x) := mul_le_mul_of_nonneg_left habs (sqrt_nonneg _)
      _ = #B * N x := by rw [← mul_assoc, hB]
  rw [hop]
  calc N (restrict B (fun _ => c) + restrict B (op A y))
      ≤ N (restrict B fun _ => c) + N (restrict B (op A y)) := N_add_le _ _
    _ ≤ |c| * √(#B : ℝ) + β * N y := by
        rw [N_restrict_const]
        exact add_le_add le_rfl ((N_restrict_le B _).trans (hβ y hysum))
    _ ≤ (#B : ℝ) / Fintype.card V * N x + β * N x :=
        add_le_add hconst (mul_le_mul_of_nonneg_left hyx hβ0)
    _ = ((#B : ℝ) / Fintype.card V + β) * N x := by ring

/-- `stay A B k v`: the probability that the walk started at `v` is in `B` at times
`0, …, k` (first-step recursion). -/
def stay : ℕ → V → ℝ
  | 0 => ind B
  | k + 1 => restrict B (op A (stay k))

theorem stay_succ (k : ℕ) (v : V) :
    stay A B (k + 1) v = if v ∈ B then ∑ w, A v w * stay A B k w else 0 := rfl

theorem stay_supp : ∀ k, ∀ v, v ∉ B → stay A B k v = 0
  | 0 => fun v hv => by simp [stay, ind, restrict, hv]
  | k + 1 => fun v hv => by simp [stay, restrict, hv]

/-- For a stochastic matrix, `stay` takes values in `[0, 1]`. -/
theorem stay_mem_Icc (hA : ∀ v w, 0 ≤ A v w) (hrow : ∀ v, ∑ w, A v w = 1) :
    ∀ k v, 0 ≤ stay A B k v ∧ stay A B k v ≤ 1
  | 0, v => by by_cases hv : v ∈ B <;> simp [stay, ind, restrict, hv]
  | k + 1, v => by
    rw [stay_succ]
    by_cases hv : v ∈ B
    · simp only [hv, ↓reduceIte]
      refine ⟨sum_nonneg fun w _ => mul_nonneg (hA v w) (stay_mem_Icc hA hrow k w).1, ?_⟩
      calc ∑ w, A v w * stay A B k w ≤ ∑ w, A v w * 1 :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (stay_mem_Icc hA hrow k w).2 (hA v w)
        _ = 1 := by simp only [mul_one, hrow]
    · simp only [hv, ↓reduceIte, le_refl, zero_le_one, and_self]

theorem N_stay [Nonempty V] (hrow : ∀ v, ∑ w, A v w = 1)
    (hβ : ∀ y : V → ℝ, ∑ v, y v = 0 → N (op A y) ≤ β * N y) (hβ0 : 0 ≤ β) :
    ∀ k, N (stay A B k) ≤ ((#B : ℝ) / Fintype.card V + β) ^ k * √(#B : ℝ)
  | 0 => by rw [stay, N_ind, pow_zero, one_mul]
  | k + 1 => by
    have hμ : 0 ≤ (#B : ℝ) / Fintype.card V + β := by positivity
    calc N (stay A B (k + 1)) ≤ ((#B : ℝ) / Fintype.card V + β) * N (stay A B k) :=
          key A B hrow hβ hβ0 _ (stay_supp A B k)
      _ ≤ ((#B : ℝ) / Fintype.card V + β) *
            (((#B : ℝ) / Fintype.card V + β) ^ k * √(#B : ℝ)) :=
          mul_le_mul_of_nonneg_left (N_stay hrow hβ hβ0 k) hμ
      _ = ((#B : ℝ) / Fintype.card V + β) ^ (k + 1) * √(#B : ℝ) := by ring

/-- **Hitting property of expander walks**: from a uniform start, the probability of staying
inside a set of density `μ` for `t` steps is at most `μ (μ + β)^t`. -/
theorem hitting [Nonempty V] (hrow : ∀ v, ∑ w, A v w = 1)
    (hβ : ∀ y : V → ℝ, ∑ v, y v = 0 → N (op A y) ≤ β * N y) (hβ0 : 0 ≤ β) (t : ℕ) :
    (∑ v, stay A B t v) / Fintype.card V ≤
      (#B : ℝ) / Fintype.card V * ((#B : ℝ) / Fintype.card V + β) ^ t := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ v, stay A B t v ≤ #B * ((#B : ℝ) / Fintype.card V + β) ^ t := by
    have h := abs_sum_le B (stay A B t) (stay_supp A B t)
    have hN := N_stay A B hrow hβ hβ0 t
    have hB : √(#B : ℝ) * √(#B : ℝ) = #B := mul_self_sqrt (Nat.cast_nonneg _)
    calc ∑ v, stay A B t v ≤ |∑ v, stay A B t v| := le_abs_self _
      _ ≤ √(#B : ℝ) * (((#B : ℝ) / Fintype.card V + β) ^ t * √(#B : ℝ)) :=
          h.trans (mul_le_mul_of_nonneg_left hN (sqrt_nonneg _))
      _ = (√(#B : ℝ) * √(#B : ℝ)) * ((#B : ℝ) / Fintype.card V + β) ^ t := by ring
      _ = #B * ((#B : ℝ) / Fintype.card V + β) ^ t := by rw [hB]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsum hn.le

/-- Weakened form: `Pr[X₀, …, X_t ∈ B] ≤ (μ + β)^(t+1)`. -/
theorem hitting_pow [Nonempty V] (hrow : ∀ v, ∑ w, A v w = 1)
    (hβ : ∀ y : V → ℝ, ∑ v, y v = 0 → N (op A y) ≤ β * N y) (hβ0 : 0 ≤ β) (t : ℕ) :
    (∑ v, stay A B t v) / Fintype.card V ≤ ((#B : ℝ) / Fintype.card V + β) ^ (t + 1) := by
  refine (hitting A B hrow hβ hβ0 t).trans ?_
  rw [pow_succ, mul_comm]
  have hμ : 0 ≤ (#B : ℝ) / Fintype.card V := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ExpanderWalk
