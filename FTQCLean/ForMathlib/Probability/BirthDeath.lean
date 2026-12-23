/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.MetropolisHastings
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Birth–death chains and the Ehrenfest urn

A birth–death chain on `{0, …, n}` moves from `k` up with probability `up k` (if `k < n`),
down with probability `down k` (if `k > 0`), and otherwise stays.

* `BirthDeath.chain_stochastic`, `BirthDeath.chain_detailedBalance`,
  `BirthDeath.chain_stationary`: every birth–death chain is **reversible**, with stationary
  weights `π k = ∏_{j < k} up j / down (j + 1)`;
* `BirthDeath.ehrenfest_stationary`: for the **Ehrenfest urn** (`N` balls in two urns, a
  uniformly random ball switches urns: `up k = (N - k) / N`, `down k = k / N`) the binomial
  weights `π k = (N choose k)` are stationary — the equilibrium of Ehrenfest's model of
  diffusion.
-/

open Finset Matrix MetropolisHastings Doeblin

namespace BirthDeath

/-- The birth–death transition matrix on `Fin (n + 1)`. -/
noncomputable def chain (n : ℕ) (up down : ℕ → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = i + 1 then up i
    else if (i : ℕ) = j + 1 then down i
    else if i = j then 1 - (if (i : ℕ) < n then up i else 0) - (if 0 < (i : ℕ) then down i else 0)
    else 0

/-- The reversible weights. -/
noncomputable def weight (up down : ℕ → ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, (up j / down (j + 1))

theorem weight_succ (up down : ℕ → ℝ) (k : ℕ) :
    weight up down (k + 1) = weight up down k * (up k / down (k + 1)) := prod_range_succ _ _

/-- **Detailed balance** for birth–death chains. -/
theorem chain_detailedBalance (n : ℕ) {up down : ℕ → ℝ} (hdown : ∀ k, down (k + 1) ≠ 0) :
    DetailedBalance (chain n up down) fun k : Fin (n + 1) => weight up down k := by
  intro i j
  simp only [chain]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first
    | omega
    | (subst_vars; rfl)
    | (rw [show (j : ℕ) = i + 1 by omega, weight_succ]; field_simp [hdown (i : ℕ)])
    | (rw [show (i : ℕ) = j + 1 by omega, weight_succ]; field_simp [hdown (j : ℕ)])
    | simp

theorem chain_stochastic (n : ℕ) {up down : ℕ → ℝ} (hup : ∀ k, 0 ≤ up k)
    (hdn : ∀ k, 0 ≤ down k) (hsum : ∀ k, up k + down k ≤ 1) : Stochastic (chain n up down) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have := hup i; have := hdn i; have := hsum i
    simp only [chain]
    split_ifs <;> linarith
  · have e : ∀ j, chain n up down i j = (if (j : ℕ) = i + 1 then up i else 0) +
        (if (i : ℕ) = j + 1 then down i else 0) +
        (if i = j then 1 - (if (i : ℕ) < n then up i else 0) -
          (if 0 < (i : ℕ) then down i else 0) else 0) := fun j => by
      simp only [chain]
      split_ifs <;> first | omega | (subst_vars; omega) | simp_all
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, sum_add_distrib, sum_ite_eq univ i]
    simp only [mem_univ, ↓reduceIte]
    have e1 : ∑ j : Fin (n + 1), (if (j : ℕ) = i + 1 then up i else 0) =
        if (i : ℕ) < n then up i else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) + 1 then up i else 0),
        sum_ite_eq' (range (n + 1))]
      simp [mem_range]
    have e2 : ∑ j : Fin (n + 1), (if (i : ℕ) = j + 1 then down i else 0) =
        if 0 < (i : ℕ) then down i else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) = k + 1 then down i else 0)]
      by_cases hi : 0 < (i : ℕ)
      · simp only [hi, ↓reduceIte]
        rw [sum_eq_single ((i : ℕ) - 1)]
        · rw [ite_eq_left_iff]; intro h; omega
        · intro k _ hk; rw [ite_eq_right_iff]; intro h; omega
        · intro h; exact absurd (mem_range.2 (by omega)) h
      · simp only [hi, ↓reduceIte]
        exact sum_eq_zero fun k _ => by rw [ite_eq_right_iff]; intro h; omega
    rw [e1, e2]
    ring

/-- **Stationarity** of the reversible weights. -/
theorem chain_stationary (n : ℕ) {up down : ℕ → ℝ} (hup : ∀ k, 0 ≤ up k)
    (hdn : ∀ k, 0 ≤ down k) (hsum : ∀ k, up k + down k ≤ 1) (hdown : ∀ k, down (k + 1) ≠ 0) :
    (fun k : Fin (n + 1) => weight up down k) ᵥ* chain n up down =
      fun k : Fin (n + 1) => weight up down k :=
  stationary_of_detailedBalance (chain_stochastic n hup hdn hsum)
    (chain_detailedBalance n hdown)

/-! ### The Ehrenfest urn -/

/-- Up-probability of the Ehrenfest urn with `N` balls (truncated to stay a probability). -/
noncomputable def ehrUp (N : ℕ) (k : ℕ) : ℝ := ((N - k : ℕ) : ℝ) / N

/-- Down-probability of the Ehrenfest urn. -/
noncomputable def ehrDown (N : ℕ) (k : ℕ) : ℝ := (min k N : ℕ) / N

theorem ehr_weight {N : ℕ} (hN : 0 < N) : ∀ k, k ≤ N → weight (ehrUp N) (ehrDown N) k = N.choose k
  | 0, _ => by simp [weight]
  | k + 1, hk => by
    rw [weight_succ, ehr_weight hN k (by omega)]
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hk1 : ((min (k + 1) N : ℕ) : ℝ) = k + 1 := by
      rw [min_eq_left hk]; push_cast; ring
    have hc := Nat.choose_succ_right_eq N k
    have hc' : (N.choose (k + 1) : ℝ) * (k + 1) = N.choose k * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast hc
    simp only [ehrUp, ehrDown, hk1]
    field_simp
    linarith

/-- **The binomial law is stationary for the Ehrenfest urn.** -/
theorem ehrenfest_stationary {N : ℕ} (hN : 0 < N) :
    (fun k : Fin (N + 1) => (N.choose k : ℝ)) ᵥ* chain N (ehrUp N) (ehrDown N) =
      fun k : Fin (N + 1) => (N.choose k : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : (fun k : Fin (N + 1) => (N.choose k : ℝ)) =
      fun k : Fin (N + 1) => weight (ehrUp N) (ehrDown N) k :=
    funext fun k => (ehr_weight hN k (by omega)).symm
  rw [hw]
  refine chain_stationary N (fun k => by unfold ehrUp; positivity)
    (fun k => by unfold ehrDown; positivity) (fun k => ?_) (fun k => ?_)
  · unfold ehrUp ehrDown
    rw [← add_div, div_le_one hN']
    have : (N - k : ℕ) + min k N = N := by omega
    exact_mod_cast this.le
  · unfold ehrDown
    have : 0 < min (k + 1) N := by omega
    positivity

end BirthDeath
