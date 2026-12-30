/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.RateOptimum

/-!
# A finite test for a proposed rate of fresh qubits

Fix a rate p/q and an initial credit c in units of 1/q qubit.
Write B for the largest gauge dimension. If a protocol lasts longer
than B (c + q ⌈log₂ B⌉) rounds within this budget, there is a periodic
choice of controls of period at most B that works indefinitely, with
no initial credit. Only the total supply at the test horizon is bounded.
After choosing a suitable phase the resulting protocol meets the bound
at every earlier and later time as well.

The proof uses the denominator bound for the optimal mean. If two
rational costs p/q and s/t differ, their difference is at least 1/(qt).
-/

open Matrix OperatorQEC

namespace Reliability.ExactMemory

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {N : KrausFamily X X} {hn : N.IsTP} {g p q c n : ℕ} {ks : List ℕ}

/-- A subspace code suffices for n rounds with the indicated total budget.
The allocation may depend on the horizon. -/
def Affordable (A : Type) [Fintype A] [DecidableEq A] (hn : N.IsTP) (p q c n : ℕ) : Prop :=
  ∃ r : List ℕ, r.length = n ∧ q * r.sum ≤ p * n + c ∧ Protects A 1 (r.map (fresh hn))

private theorem price_gap {s t a b u : ℕ} (h : p * t < q * s)
    (h₁ : s * n ≤ t * (a + b)) (h₂ : q * a ≤ p * n + u) :
    n ≤ t * (u + q * b) := by
  have h₃ := (Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)).trans
    ((Nat.mul_assoc q s n).le.trans (Nat.mul_le_mul_left q h₁))
  rw [Nat.succ_mul, Nat.mul_left_comm q t, Nat.mul_add q] at h₃
  have h₄ := h₃.trans (Nat.mul_le_mul_left t (Nat.add_le_add_right h₂ _))
  rw [Nat.add_assoc, Nat.mul_add t (p * n), Nat.mul_left_comm t p, ← Nat.mul_assoc p] at h₄
  exact Nat.le_of_add_le_add_left h₄

variable [Nonempty A]

/-- Every single sufficiently long protocol certifies an upper bound
on the optimal periodic price. -/
theorem OptimalPeriod.rate_le (h : OptimalPeriod A hn g ks)
    (s : Affordable A hn p q c n)
    (hl : (Fintype.card X / Fintype.card A) *
      (c + q * Nat.clog 2 (Fintype.card X / Fintype.card A)) < n) :
    q * ks.sum ≤ p * ks.length := by
  obtain ⟨r, hr, hc, hp⟩ := s
  have hu := (h.subspace n).2.2.2 r hr hp
  by_contra! hlt
  exact (not_le_of_gt hl) ((price_gap hlt hu hc).trans (Nat.mul_le_mul_right _ h.short))

/-- If the mean is affordable, the same periodic schedule works at
every horizon with no initial credit. -/
theorem OptimalPeriod.affordable (h : OptimalPeriod A hn g ks) (hw : q * ks.sum ≤ p * ks.length)
    (c n : ℕ) : Affordable A hn p q c n := by
  obtain ⟨hl, hc, hp, _⟩ := h.subspace n
  refine ⟨schedule ks n, hl, le_trans ?_ (Nat.le_add_right _ _), hp⟩
  apply Nat.le_of_mul_le_mul_left _ h.positive
  rw [Nat.mul_left_comm ks.length q, Nat.mul_left_comm ks.length p]
  exact (Nat.mul_le_mul_left _ hc).trans
    (by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right n hw)

/-- A finite test with no prior assumption on correctability. It also
produces a code that can be used repeatedly. -/
theorem affordable_iff_period
    (hl : (Fintype.card X / Fintype.card A) *
      (c + q * Nat.clog 2 (Fintype.card X / Fintype.card A)) < n) :
    Affordable A hn p q c n ↔
      ∃ (m : ℕ) (l : List ℕ), OptimalPeriod A hn m l ∧ q * l.sum ≤ p * l.length := by
  constructor
  · intro s
    obtain ⟨r, hr, hc, hp⟩ := s
    have hr' : r ≠ [] := by
      intro hz
      rw [hz, List.length_nil] at hr
      omega
    obtain ⟨m, l, h⟩ := optimal_period hn ((protects_iff.mp hp).input_pos hr')
    exact ⟨m, l, h, h.rate_le ⟨r, hr, hc, hp⟩ hl⟩
  · rintro ⟨_, _, h, hw⟩
    exact h.affordable hw c n

/-- All-horizon criterion. One sufficiently long experiment with
initial credit decides every horizon with zero credit. -/
theorem rate_finite_test
    (hl : (Fintype.card X / Fintype.card A) *
      (c + q * Nat.clog 2 (Fintype.card X / Fintype.card A)) < n) :
    Affordable A hn p q c n ↔ ∀ m, Affordable A hn p q 0 m := by
  rw [affordable_iff_period hl]
  constructor
  · rintro ⟨_, _, h, hw⟩
    exact h.affordable hw 0
  · intro h
    apply (affordable_iff_period hl).mp
    obtain ⟨r, hr, hc, hp⟩ := h n
    exact ⟨r, hr, by omega, hp⟩

end Reliability.ExactMemory
