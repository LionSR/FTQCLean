/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# Bruss' odds theorem

Independent events `I₀, …, I_{n-1}` occur with probabilities `p k < 1`; we observe them in
order and want to stop on the **last** success. The threshold rule `s` stops at the first
success with index `≥ s`; it wins iff exactly one success occurs in `[s, n)`, which has
probability `win s = ∑_{k ∈ [s,n)} p k ∏_{j ∈ [s,n), j ≠ k} (1 - p j)`.

* `OddsTheorem.win_eq`: `win s = Q s · R s` with `Q s = ∏ (1 - p k)` and the summed odds
  `R s = ∑ p k / (1 - p k)` over `[s, n)`;
* `OddsTheorem.win_sub`: `win s - win (s + 1) = Q (s + 1) · p s · (1 - R (s + 1))`;
* `OddsTheorem.optimal`: **the odds theorem** — the best threshold is the last index `s*` at
  which the summed odds `R s*` still reach `1` (Bruss 2000). The secretary problem is the
  special case `p k = 1 / (k + 1)`.
-/

open Finset

namespace OddsTheorem

variable (p : ℕ → ℝ) (n : ℕ)

/-- Probability of no success in `[s, n)`. -/
noncomputable def Q (s : ℕ) : ℝ := ∏ k ∈ Ico s n, (1 - p k)

/-- The summed odds over `[s, n)`. -/
noncomputable def R (s : ℕ) : ℝ := ∑ k ∈ Ico s n, p k / (1 - p k)

/-- Probability of exactly one success in `[s, n)`: the win probability of threshold `s`. -/
noncomputable def win (s : ℕ) : ℝ :=
  ∑ k ∈ Ico s n, p k * ∏ j ∈ (Ico s n).erase k, (1 - p j)

variable {p n}

theorem win_eq (hp : ∀ k, p k < 1) (s : ℕ) : win p n s = Q p n s * R p n s := by
  simp only [win, Q, R, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : 1 - p k ≠ 0 := by linarith [hp k]
  rw [← mul_prod_erase _ _ hk]
  field_simp

theorem Q_succ {s : ℕ} (hs : s < n) : Q p n s = (1 - p s) * Q p n (s + 1) := by
  simp only [Q]
  rw [prod_eq_prod_Ico_succ_bot hs]

theorem R_succ {s : ℕ} (hs : s < n) : R p n s = p s / (1 - p s) + R p n (s + 1) := by
  simp only [R]
  rw [sum_eq_sum_Ico_succ_bot hs]

theorem win_sub (hp : ∀ k, p k < 1) {s : ℕ} (hs : s < n) :
    win p n s - win p n (s + 1) = Q p n (s + 1) * p s * (1 - R p n (s + 1)) := by
  rw [win_eq hp, win_eq hp, Q_succ hs, R_succ hs]
  have : 1 - p s ≠ 0 := by linarith [hp s]
  field_simp
  ring

theorem Q_nonneg (hp : ∀ k, p k < 1) (s : ℕ) : 0 ≤ Q p n s :=
  prod_nonneg fun k _ => by linarith [hp k]

theorem step_down (hp0 : ∀ k, 0 ≤ p k) (hp : ∀ k, p k < 1) {s : ℕ} (hs : s < n)
    (hR : R p n (s + 1) ≤ 1) : win p n (s + 1) ≤ win p n s := by
  have := win_sub hp hs
  have : 0 ≤ Q p n (s + 1) * p s * (1 - R p n (s + 1)) :=
    mul_nonneg (mul_nonneg (Q_nonneg hp _) (hp0 s)) (by linarith)
  linarith

theorem step_up (hp0 : ∀ k, 0 ≤ p k) (hp : ∀ k, p k < 1) {s : ℕ} (hs : s < n)
    (hR : 1 ≤ R p n (s + 1)) : win p n s ≤ win p n (s + 1) := by
  have := win_sub hp hs
  have : Q p n (s + 1) * p s * (1 - R p n (s + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Q_nonneg hp _) (hp0 s)) (by linarith)
  linarith

/-- **Bruss' odds theorem** (among threshold rules): if the summed odds are at least `1` up to
`s*` and at most `1` beyond it, then `s*` is an optimal threshold. -/
theorem optimal (hp0 : ∀ k, 0 ≤ p k) (hp : ∀ k, p k < 1) {sstar : ℕ} (hsn : sstar ≤ n)
    (hbefore : ∀ t, 0 < t → t ≤ sstar → 1 ≤ R p n t)
    (hafter : ∀ t, sstar < t → R p n t ≤ 1) {t : ℕ} (ht : t ≤ n) :
    win p n t ≤ win p n sstar := by
  have up : ∀ d u, u + d ≤ sstar → win p n u ≤ win p n (u + d) := by
    intro d
    induction d with
    | zero => intro u _; simp
    | succ d ih =>
      intro u hu
      refine (ih u (by omega)).trans ?_
      rw [← add_assoc]
      exact step_up hp0 hp (by omega) (hbefore _ (by omega) (by omega))
  have down : ∀ d, sstar + d ≤ n → win p n (sstar + d) ≤ win p n sstar := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      refine le_trans ?_ (ih (by omega))
      rw [← add_assoc]
      exact step_down hp0 hp (by omega) (hafter _ (by omega))
  rcases le_total t sstar with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact up d t le_rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact down d ht

end OddsTheorem
