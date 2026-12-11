/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cheap talk: Crawford–Sobel partition equilibria (uniform–quadratic case)

The sender knows a type `t ∈ [0, 1]` (uniform) and sends a costless message; the receiver then
takes an action `y`. Payoffs are `-(y - t)²` for the receiver and `-(y - t - b)²` for the
sender, with bias `b > 0`. In a partition equilibrium with `N` intervals
`0 = a₀ < a₁ < ⋯ < a_N = 1`, the receiver plays the midpoint `yᵢ = (a_{i-1} + aᵢ) / 2` on
interval `i`, and each boundary type `aᵢ` is indifferent between `yᵢ` and `y_{i+1}`.

* `CheapTalk.indiff_iff`: the indifference condition is the second-order recursion
  `a_{i+1} - aᵢ = aᵢ - a_{i-1} + 4 b`;
* `CheapTalk.closed_form`: so `aᵢ = i a₁ + 2 i (i - 1) b`;
* `CheapTalk.exists_iff`: an `N`-interval equilibrium exists iff `2 N (N - 1) b < 1`;
* `CheapTalk.best_response`: in such a partition, every type `t ∈ [a_{i-1}, aᵢ]` prefers the
  action `yᵢ` to every other `yⱼ` — the partition is an equilibrium;
* `CheapTalk.babbling_exists`, `CheapTalk.babbling`: the one-interval (uninformative)
  equilibrium always exists, while for `b ≥ 1/4` it is the only one.

## References

* V. Crawford, J. Sobel, *Strategic information transmission*, Econometrica 50 (1982).
-/

namespace CheapTalk

/-- The receiver's action on interval `i` (for `1 ≤ i`). -/
noncomputable def act (a : ℕ → ℝ) (i : ℕ) : ℝ := (a (i - 1) + a i) / 2

/-- **Indifference of the boundary type** `aᵢ` between `yᵢ` and `y_{i+1}` is the recursion
`a_{i+1} - aᵢ = aᵢ - a_{i-1} + 4b` (given the two actions differ). -/
theorem indiff_iff {b x y z : ℝ} (hxz : x < z) :
    ((x + y) / 2 - y - b) ^ 2 = ((y + z) / 2 - y - b) ^ 2 ↔ z - y = y - x + 4 * b := by
  constructor
  · intro h
    have h' : ((x + y) / 2 - y - b - ((y + z) / 2 - y - b)) *
        ((x + y) / 2 - y - b + ((y + z) / 2 - y - b)) = 0 := by ring_nf; nlinarith [h]
    rcases mul_eq_zero.mp h' with h1 | h1
    · exfalso; linarith
    · linarith
  · intro h
    have : (y + z) / 2 - y - b = -((x + y) / 2 - y - b) := by linarith
    rw [this, neg_sq]

/-- A partition satisfying the indifference recursion. -/
def IsRec (b : ℝ) (a : ℕ → ℝ) : Prop := ∀ i, a (i + 2) - a (i + 1) = a (i + 1) - a i + 4 * b

theorem closed_form {b : ℝ} {a : ℕ → ℝ} (ha : IsRec b a) (h0 : a 0 = 0) :
    ∀ i : ℕ, a i = i * a 1 + 2 * i * (i - 1) * b
  | 0 => by simp [h0]
  | 1 => by simp
  | i + 2 => by
    have h1 := closed_form ha h0 i
    have h2 := closed_form ha h0 (i + 1)
    have := ha i
    push_cast at h1 h2 ⊢
    linarith

/-- The canonical `N`-interval partition. -/
noncomputable def part (b : ℝ) (N : ℕ) (i : ℕ) : ℝ :=
  i * ((1 - 2 * N * (N - 1) * b) / N) + 2 * i * (i - 1) * b

theorem part_rec (b : ℝ) (N : ℕ) : IsRec b (part b N) := fun i => by
  simp only [part]; push_cast; ring

theorem part_zero (b : ℝ) (N : ℕ) : part b N 0 = 0 := by simp [part]

theorem part_N (b : ℝ) {N : ℕ} (hN : 0 < N) : part b N N = 1 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [part]; field_simp; ring

/-- **Existence of `N`-interval equilibria**: a strictly increasing partition with `a₀ = 0`,
`a_N = 1` and the indifference recursion exists iff `2 N (N - 1) b < 1`. -/
theorem exists_iff {b : ℝ} (hb : 0 ≤ b) {N : ℕ} (hN : 0 < N) :
    (∃ a : ℕ → ℝ, IsRec b a ∧ a 0 = 0 ∧ a N = 1 ∧ ∀ i < N, a i < a (i + 1)) ↔
      2 * N * (N - 1) * b < 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨a, hr, h0, hN1, hinc⟩
    have h1 := hinc 0 hN
    rw [h0] at h1
    have := closed_form hr h0 N
    rw [hN1] at this
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : 0 < (N : ℝ) * a 1 := mul_pos hN' (by simpa using h1)
    linarith
  · intro h
    refine ⟨part b N, part_rec b N, part_zero b N, part_N b hN, fun i _ => ?_⟩
    simp only [part]
    push_cast
    have : 0 < (1 - 2 * N * (N - 1) * b) / N := div_pos (by linarith) hN'
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hb]

/-- **The partition is an equilibrium**: with a strictly increasing partition satisfying the
indifference recursion, every type in the `i`-th interval weakly prefers `yᵢ` to every `yⱼ`. -/
theorem best_response {b : ℝ} {a : ℕ → ℝ} (hr : IsRec b a)
    (hinc : ∀ i, a i < a (i + 1)) {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht1 : a (i - 1) ≤ t)
    (ht2 : t ≤ a i) (j : ℕ) (hj : 1 ≤ j) :
    (act a i - t - b) ^ 2 ≤ (act a j - t - b) ^ 2 := by
  have hmono : StrictMono a := strictMono_nat_of_lt_succ hinc
  -- consecutive midpoints of actions are the boundaries shifted by `b`
  have hmid : ∀ k, 1 ≤ k → (act a k + act a (k + 1)) / 2 = a k + b := fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := hr m
    simp only [act, Nat.add_sub_cancel]
    linarith
  have hact : StrictMono fun k => act a (k + 1) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    simp only [act, Nat.add_sub_cancel]
    linarith [hinc k, hinc (k + 1)]
  obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht1
  rcases lt_trichotomy j i with hji | rfl | hji
  · -- `yⱼ ≤ y_{i-1} < yᵢ` and `t + b ≥ a_{i-1} + b = midpoint(y_{i-1}, yᵢ)`
    obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hm := hmid (i + 1) (by omega)
    have hle : act a (j + 1) ≤ act a (i + 1) := hact.monotone (by omega)
    have hlt : act a (i + 1) < act a (i + 1 + 1) := hact (by omega)
    have : a (i + 1) + b ≤ t + b := by linarith
    nlinarith
  · exact le_rfl
  · -- `yᵢ < y_{i+1} ≤ yⱼ` and `t + b ≤ aᵢ + b = midpoint(yᵢ, y_{i+1})`
    have hm := hmid (i + 1) (by omega)
    have hle : act a (i + 1 + 1) ≤ act a (j + 1) := hact.monotone (by omega)
    have hlt : act a (i + 1) < act a (i + 1 + 1) := hact (by omega)
    nlinarith

/-- The uninformative (babbling) partition `{[0, 1]}` is always an equilibrium. -/
theorem babbling_exists {b : ℝ} (hb : 0 ≤ b) :
    ∃ a : ℕ → ℝ, IsRec b a ∧ a 0 = 0 ∧ a 1 = 1 ∧ ∀ i < 1, a i < a (i + 1) := by
  simpa using (exists_iff hb one_pos).mpr (by norm_num)

/-- **Only babbling for large bias**: if `b ≥ 1/4` no informative equilibrium exists. -/
theorem babbling {b : ℝ} (hb : 1 / 4 ≤ b) {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ a : ℕ → ℝ, IsRec b a ∧ a 0 = 0 ∧ a N = 1 ∧ ∀ i < N, a i < a (i + 1) := by
  rw [exists_iff (by linarith) (by omega)]
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (4 : ℝ) ≤ 2 * N * (N - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : (0 : ℝ) ≤ 2 * N * (N - 1))]

end CheapTalk
