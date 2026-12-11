/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Monderer–Shapley characterization of exact potential games

A game with players `Fin n`, strategy sets `σ i` and utilities `u i` is an *exact potential
game* if some `P` satisfies
`u i (y[i ↦ s]) - u i y = P (y[i ↦ s]) - P y` for every unilateral deviation.

**Theorem (Monderer–Shapley 1996).**  A game is an exact potential game iff along every
4-cycle of unilateral deviations by two players `i ≠ j`
`x → x[j ↦ b] → x[j ↦ b, i ↦ a] → x[i ↦ a] → x`
the deviators' utility changes sum to zero.

The potential is built from a base profile `z`: `P y` is the total utility gain when the
players switch from `z` to `y` one at a time, in the order `0, 1, …, n - 1`.  The 4-cycle
condition makes the changes of these gains under a deviation of player `i` telescope.

## Main results

* `IsPotential.cycle`: potentials force the 4-cycle condition.
* `isPotential_of_cycle`: the 4-cycle condition yields the potential `pot u z`.
* `isPotential_iff`: the characterization.
* `IsPotential.sub_const`: any two potentials differ by a constant.
-/

open Finset

namespace MondererShapley

variable {n : ℕ} {σ : Fin n → Type*} (u : Fin n → (∀ i, σ i) → ℝ)

/-- Exact potential. -/
def IsPotential (P : (∀ i, σ i) → ℝ) : Prop :=
  ∀ i (y : ∀ i, σ i) (s : σ i), u i (Function.update y i s) - u i y =
    P (Function.update y i s) - P y

/-- The 4-cycle condition. -/
def Cycle : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ (x : ∀ l, σ l) (a : σ i) (b : σ j),
    (u j (Function.update x j b) - u j x) +
      (u i (Function.update (Function.update x j b) i a) - u i (Function.update x j b)) +
      (u j (Function.update x i a) - u j (Function.update (Function.update x j b) i a)) +
      (u i x - u i (Function.update x i a)) = 0

variable {u}

/-- **Potentials force the 4-cycle condition.** -/
theorem IsPotential.cycle {P : (∀ i, σ i) → ℝ} (hP : IsPotential u P) : Cycle u := by
  intro i j hij x a b
  have h1 := hP j x b
  have h2 := hP i (Function.update x j b) a
  have h3 := hP j (Function.update (Function.update x j b) i a) (x j)
  have h4 := hP i (Function.update x i a) (x i)
  have e3 : Function.update (Function.update (Function.update x j b) i a) j (x j) =
      Function.update x i a := by
    rw [Function.update_comm hij.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne hij.symm _ _).symm
  have e4 : Function.update (Function.update x i a) i (x i) = x := by
    rw [Function.update_idem, Function.update_eq_self]
  rw [e3] at h3
  rw [e4] at h4
  linarith

/-- The profile using `y` on players `< k` and `z` on the rest. -/
def mix (y z : ∀ i, σ i) (k : ℕ) : ∀ i, σ i := fun j => if j.val < k then y j else z j

/-- The canonical potential built from the base profile `z`. -/
def pot (u : Fin n → (∀ i, σ i) → ℝ) (z : ∀ i, σ i) (y : ∀ i, σ i) : ℝ :=
  ∑ k : Fin n, (u k (mix y z (k + 1)) - u k (mix y z k))

theorem mix_zero (y z : ∀ i, σ i) : mix y z 0 = z := by
  funext j; simp [mix]

theorem mix_n (y z : ∀ i, σ i) : mix y z n = y := by
  funext j; simp [mix, j.isLt]

theorem mix_succ (y z : ∀ i, σ i) (k : Fin n) :
    mix y z (k + 1) = Function.update (mix y z k) k (y k) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [mix]
  · have : j.val ≠ k.val := fun h => hj (Fin.ext h)
    simp only [mix, Function.update_of_ne hj]
    by_cases h : j.val < k.val
    · simp [h, Nat.lt_succ_of_lt h]
    · have : ¬ j.val < k.val + 1 := by omega
      simp [h, this]

theorem mix_update_le (y z : ∀ i, σ i) (i : Fin n) (s : σ i) {k : ℕ} (hk : k ≤ i.val) :
    mix (Function.update y i s) z k = mix y z k := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mix, show ¬ j.val < k by omega]
  · simp [mix, Function.update_of_ne hj]

theorem mix_update_gt (y z : ∀ i, σ i) (i : Fin n) (s : σ i) {k : ℕ} (hk : i.val < k) :
    mix (Function.update y i s) z k = Function.update (mix y z k) i s := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mix, hk]
  · simp [mix, Function.update_of_ne hj]

/-- **The 4-cycle condition yields a potential.** -/
theorem isPotential_of_cycle (hc : Cycle u) (z : ∀ i, σ i) : IsPotential u (pot u z) := by
  intro i y s
  set y' := Function.update y i s
  -- `D k`: the change of `u i` caused by the deviation at stage `k`
  set D : ℕ → ℝ := fun k => u i (mix y' z k) - u i (mix y z k) with hD
  have hstep : ∀ k : Fin n, (u k (mix y' z (k + 1)) - u k (mix y' z k)) -
      (u k (mix y z (k + 1)) - u k (mix y z k)) = D (k + 1) - D k := by
    intro k
    simp only [hD]
    rcases lt_trichotomy k.val i.val with hki | hki | hki
    · rw [mix_update_le y z i s hki.le, mix_update_le y z i s (by omega : k.val + 1 ≤ i.val)]
      ring
    · have hk : k = i := Fin.ext hki
      subst hk
      rw [mix_update_le y z k s le_rfl]
      ring
    · have hik : i ≠ k := fun h => by rw [h] at hki; exact lt_irrefl _ hki
      have hcyc := hc i k hik (mix y z k) s (y k)
      have e1 : Function.update (mix y z k) k (y k) = mix y z (k + 1) := (mix_succ y z k).symm
      have e2 : Function.update (mix y z (k + 1)) i s = mix y' z (k + 1) :=
        (mix_update_gt y z i s (by omega)).symm
      have e3 : Function.update (mix y z k) i s = mix y' z k :=
        (mix_update_gt y z i s hki).symm
      rw [e1, e2, e3] at hcyc
      linarith
  have htel : pot u z y' - pot u z y = D n - D 0 := by
    unfold pot
    rw [← sum_sub_distrib, sum_congr rfl fun k _ => hstep k]
    rw [Fin.sum_univ_eq_sum_range (fun k => D (k + 1) - D k), sum_range_sub]
  rw [htel]
  simp only [hD, mix_n, mix_zero, sub_self, sub_zero]

/-- **Monderer–Shapley.**  A finite-player game is an exact potential game iff it satisfies
the 4-cycle condition. -/
theorem isPotential_iff (z : ∀ i, σ i) :
    (∃ P, IsPotential u P) ↔ Cycle u :=
  ⟨fun ⟨_, hP⟩ => hP.cycle, fun hc => ⟨pot u z, isPotential_of_cycle hc z⟩⟩

/-- **Uniqueness.**  Two exact potentials differ by a constant. -/
theorem IsPotential.sub_const {P Q : (∀ i, σ i) → ℝ} (hP : IsPotential u P)
    (hQ : IsPotential u Q) (y z : ∀ i, σ i) : P y - Q y = P z - Q z := by
  have h : ∀ k : ℕ, k ≤ n → P (mix y z k) - Q (mix y z k) = P z - Q z := by
    intro k
    induction k with
    | zero => intro; rw [mix_zero]
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have e := mix_succ y z ⟨k, hkn⟩
      simp only at e
      have h1 := hP ⟨k, hkn⟩ (mix y z k) (y ⟨k, hkn⟩)
      have h2 := hQ ⟨k, hkn⟩ (mix y z k) (y ⟨k, hkn⟩)
      rw [← e] at h1 h2
      have := ih (by omega)
      linarith
  have := h n le_rfl
  rwa [mix_n] at this

end MondererShapley
