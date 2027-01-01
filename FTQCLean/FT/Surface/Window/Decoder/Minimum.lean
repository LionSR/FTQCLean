/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Search

/-!
# Exact minimum and capacity of the counter search

If a feasible word has been visited, the incumbent is feasible
and at least as light. The stopping state is absorbing.
-/

open Finset Matrix

namespace SurfaceComputation.Window

namespace Search

variable {V J : Type} [Fintype V] [Fintype J] (H : Matrix J V F2)
    (order : V ≃ Fin (Fintype.card V)) (y : J → F2)

def Within (a x : V → F2) := H *ᵥ a = y ∧ hammingNorm a ≤ hammingNorm x

theorem improves (a x : V → F2) (hx : H *ᵥ x = y) :
    Within H y (select H y a x) x := by
  unfold select
  split
  · exact ⟨hx, le_rfl⟩
  next h =>
    simp only [hx, true_and, not_or, ne_eq, not_not, not_lt] at h
    exact h

theorem retains {a x : V → F2} (h : Within H y a x) (v : V → F2) :
    Within H y (select H y a v) x := by
  unfold select
  split
  · next t => exact ⟨t.1, (t.2.resolve_left (not_not.mpr h.1)).le.trans h.2⟩
  exact h

theorem progress {k : ℕ} (hk : k < 2 ^ Fintype.card V) :
    (run H order y (k + 1)).2.2 =
      select H y (run H order y k).2.2 (word order k) := by
  obtain ⟨a, b⟩ := clock H order y hk.le
  rw [next]
  simp [tick, a, b, hk]

theorem through {m k : ℕ} (hm : m ≤ 2 ^ Fintype.card V) (hk : k < m)
    (hx : H *ᵥ word order k = y) :
    Within H y (run H order y m).2.2 (word order k) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [progress H order y (show m < 2 ^ Fintype.card V by omega)]
    by_cases h : k = m
    · subst k
      exact improves H y _ _ hx
    exact retains H y (ih (by omega) (by omega)) _

theorem optimal {x : V → F2} (hx : H *ᵥ x = y) :
    H *ᵥ solve H order y = y ∧ hammingNorm (solve H order y) ≤ hammingNorm x := by
  obtain ⟨k, hk, rfl⟩ := covers order x
  exact through H order y le_rfl hk hx

theorem stops :
    tick H order (run H order y (2 ^ Fintype.card V)) = run H order y (2 ^ Fintype.card V) := by
  obtain ⟨_, b⟩ := clock H order y le_rfl
  simp [tick, b]

theorem infeasible (h : ∀ x, H *ᵥ x ≠ y) : solve H order y = 0 := by
  have all (k : ℕ) (hk : k ≤ 2 ^ Fintype.card V) : (run H order y k).2.2 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [progress H order y (show k < 2 ^ Fintype.card V by omega)]
      simp [select, h, ih (by omega)]
  exact all _ le_rfl

private theorem seen {k : ℕ} (hk : k < 2 ^ Fintype.card V) :
    ∃ j ≤ k, word order j = (run H order y (k + 1)).2.2 := by
  induction k with
  | zero =>
    have zero : word order 0 = 0 := by
      funext a
      simp [word]
    rw [progress _ _ _ hk, zero]
    refine ⟨0, le_rfl, ?_⟩
    rw [zero, select]
    split <;> rfl
  | succ k ih =>
    rw [progress _ _ _ hk, select]
    split
    · exact ⟨_, le_rfl, rfl⟩
    obtain ⟨j, h, w⟩ := ih (by omega)
    exact ⟨j, h.trans (Nat.le_succ k), w⟩

/-- Among feasible minimum-weight candidates the counter keeps
the first one. No secondary selector receives the syndrome. -/
theorem first {k : ℕ} (hk : k < 2 ^ Fintype.card V)
    (hx : H *ᵥ word order k = y)
    (light : ∀ x, H *ᵥ x = y → hammingNorm (word order k) ≤ hammingNorm x) :
    ∃ j ≤ k, word order j = solve H order y := by
  have fixed (m : ℕ) (h : k < m) (hm : m ≤ 2 ^ Fintype.card V) :
      (run H order y m).2.2 = (run H order y (k + 1)).2.2 := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases eq : m = k
      · rw [eq]
      have lt : k < m := by omega
      obtain ⟨ok, bound⟩ := through H order y (Nat.le_of_succ_le hm) lt hx
      rw [progress H order y hm, select, ite_eq_right]
      · exact ih lt (Nat.le_of_succ_le hm)
      rintro ⟨f, ne | better⟩
      · exact ne ok
      exact better.not_ge (bound.trans (light _ f))
  rw [solve, fixed _ hk le_rfl]
  exact seen H order y hk

theorem capacity [DecidableEq J] [DecidableEq V] :
    Fintype.card (State J V) ≤ 2 ^ (Fintype.card J + 2 * Fintype.card V + 1) := by
  simp only [State, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl]
  rw [add_assoc, two_mul, add_assoc, add_comm (Fintype.card V) 1,
    ← add_assoc (Fintype.card V), pow_add, pow_add, pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by
    have : 0 < 2 ^ Fintype.card V := by positivity
    omega))

end Search

end SurfaceComputation.Window
