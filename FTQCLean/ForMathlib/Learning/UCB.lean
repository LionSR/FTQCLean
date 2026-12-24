/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The UCB algorithm for stochastic bandits: the good-event regret bound

There are `K` arms with means `μᵢ`, and `o` is an optimal arm. The player picks arm `aₜ` at
time `t`. Let `Nᵢ(t)` be the number of pulls of arm `i` before time `t` and `mᵢ(t)` its
empirical mean. UCB picks, after `K` initial rounds that pull every arm once, an arm maximizing
the index `mᵢ(t) + c/√Nᵢ(t)`.

On the *good event* that every confidence interval is valid, `|mᵢ(t) - μᵢ| ≤ c/√Nᵢ(t)` for all
`t ≥ K` and all arms (with `c = √(2 log T)` this has probability `1 - O(K/T)` by Hoeffding's
inequality and a union bound):

* `UCB.count_le`: a suboptimal arm with gap `Δᵢ = μ_o - μᵢ > 0` is pulled at most
  `max(Nᵢ(K), 4c²/Δᵢ² + 1)` times, since pulling it at time `t` forces
  `Δᵢ ≤ 2c/√Nᵢ(t)`.
* `UCB.regret_eq`: the pseudo-regret `∑ₜ (μ_o - μ_{aₜ})` equals `∑ᵢ Δᵢ Nᵢ(T)`.

**Theorem** (`UCB.regret_le`; Auer–Cesa-Bianchi–Fischer 2002). On the good event, with the
initial round-robin, the regret up to time `T ≥ K` is at most `∑_{i : Δᵢ > 0} (4c²/Δᵢ + Δᵢ)`.

## References

* P. Auer, N. Cesa-Bianchi and P. Fischer, *Finite-time analysis of the multiarmed bandit
  problem*, Mach. Learn. 47 (2002).
* T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Ch. 7.
-/

open Finset Real

namespace UCB

variable {K : ℕ}

/-- The number of pulls of arm `i` before time `t`. -/
def N (a : ℕ → Fin K) (i : Fin K) (t : ℕ) : ℕ := #((range t).filter fun s => a s = i)

theorem N_succ (a : ℕ → Fin K) (i : Fin K) (t : ℕ) :
    N a i (t + 1) = N a i t + if a t = i then 1 else 0 := by
  simp only [N, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- **Pulling a suboptimal arm forces a small count.** -/
theorem gap_le {a : ℕ → Fin K} {m : Fin K → ℕ → ℝ} {μ : Fin K → ℝ} {c : ℝ} {o i : Fin K} {t : ℕ}
    (hpick : ∀ j, m j t + c / √(N a j t) ≤ m (a t) t + c / √(N a (a t) t))
    (hgood : ∀ j, |m j t - μ j| ≤ c / √(N a j t)) (hat : a t = i) :
    μ o - μ i ≤ 2 * (c / √(N a i t)) := by
  have h1 := hpick o
  rw [hat] at h1
  have h2 := abs_le.mp (hgood o)
  have h3 := abs_le.mp (hgood i)
  linarith [h2.1, h3.2]

theorem count_bound {c Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} (hn : 0 < n)
    (h : Δ ≤ 2 * (c / √n)) : (n : ℝ) ≤ 4 * c ^ 2 / Δ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.mpr hn'
  have h' : Δ * √n ≤ 2 * c := by
    rw [mul_div_assoc', le_div_iff₀ hs] at h; linarith
  rw [le_div_iff₀ (by positivity)]
  have hsq : (Δ * √n) ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
  rw [mul_pow, sq_sqrt hn'.le] at hsq
  nlinarith

/-- **Count bound for a suboptimal arm** on the good event. -/
theorem count_le {a : ℕ → Fin K} {m : Fin K → ℕ → ℝ} {μ : Fin K → ℝ} {c : ℝ} {o i : Fin K}
    (hΔ : 0 < μ o - μ i)
    (hpick : ∀ t, K ≤ t → ∀ j, m j t + c / √(N a j t) ≤ m (a t) t + c / √(N a (a t) t))
    (hgood : ∀ t, K ≤ t → ∀ j, |m j t - μ j| ≤ c / √(N a j t))
    (hpos : ∀ t, K ≤ t → ∀ j, 0 < N a j t) :
    ∀ T, K ≤ T → (N a i T : ℝ) ≤ max (N a i K : ℝ) (4 * c ^ 2 / (μ o - μ i) ^ 2 + 1) := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ T hT ih =>
    rw [N_succ]
    split_ifs with hat
    · have hg := gap_le (o := o) (hpick T hT) (hgood T hT) hat
      have := count_bound hΔ (hpos T hT i) hg
      push_cast
      exact le_max_of_le_right (by linarith)
    · simpa using ih

/-- **Regret decomposition**: `∑_{t<T} (μ_o - μ_{aₜ}) = ∑ᵢ (μ_o - μᵢ) Nᵢ(T)`. -/
theorem regret_eq (a : ℕ → Fin K) (μ : Fin K → ℝ) (o : Fin K) (T : ℕ) :
    ∑ t ∈ range T, (μ o - μ (a t)) = ∑ i, (μ o - μ i) * N a i T := by
  simp only [N]
  rw [← sum_fiberwise (range T) a (fun t => μ o - μ (a t))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul, mul_comm]

/-- **UCB regret on the good event**, with round-robin initialization (`aₜ = t` for `t < K`). -/
theorem regret_le {a : ℕ → Fin K} {m : Fin K → ℕ → ℝ} {μ : Fin K → ℝ} {c : ℝ} {o : Fin K}
    (hopt : ∀ j, μ j ≤ μ o)
    (hinit : ∀ t (ht : t < K), a t = ⟨t, ht⟩)
    (hpick : ∀ t, K ≤ t → ∀ j, m j t + c / √(N a j t) ≤ m (a t) t + c / √(N a (a t) t))
    (hgood : ∀ t, K ≤ t → ∀ j, |m j t - μ j| ≤ c / √(N a j t)) {T : ℕ} (hT : K ≤ T) :
    ∑ t ∈ range T, (μ o - μ (a t)) ≤
      ∑ i ∈ univ.filter (fun i => μ i < μ o), (4 * c ^ 2 / (μ o - μ i) + (μ o - μ i)) := by
  -- after initialization every arm has been pulled exactly once
  have hNK : ∀ j, N a j K = 1 := by
    intro j
    simp only [N]
    rw [card_eq_one]
    refine ⟨j, ?_⟩
    ext s
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hs, hsj⟩; rw [hinit s hs] at hsj; rw [← hsj]
    · rintro rfl; exact ⟨j.isLt, by rw [hinit j j.isLt]⟩
  have hpos : ∀ t, K ≤ t → ∀ j, 0 < N a j t := by
    intro t ht j
    have : N a j K ≤ N a j t := card_le_card (filter_subset_filter _ (range_mono ht))
    rw [hNK] at this; omega
  rw [regret_eq, ← sum_filter_add_sum_filter_not univ (fun i => μ i < μ o)]
  have hzero : ∑ i ∈ univ.filter (fun i => ¬ μ i < μ o), (μ o - μ i) * N a i T = 0 :=
    sum_eq_zero fun i hi => by
      have := (mem_filter.mp hi).2
      have : μ i = μ o := le_antisymm (hopt i) (not_lt.mp this)
      simp [this]
  rw [hzero, add_zero]
  refine sum_le_sum fun i hi => ?_
  have hΔ : 0 < μ o - μ i := sub_pos.mpr (mem_filter.mp hi).2
  have hc := count_le hΔ hpick hgood hpos T hT
  rw [hNK, Nat.cast_one] at hc
  have hb : (N a i T : ℝ) ≤ 4 * c ^ 2 / (μ o - μ i) ^ 2 + 1 :=
    hc.trans (max_le (by have : 0 ≤ 4 * c ^ 2 / (μ o - μ i) ^ 2 := by positivity
                         linarith) le_rfl)
  calc (μ o - μ i) * N a i T ≤ (μ o - μ i) * (4 * c ^ 2 / (μ o - μ i) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hb hΔ.le
    _ = 4 * c ^ 2 / (μ o - μ i) + (μ o - μ i) := by field_simp

end UCB
