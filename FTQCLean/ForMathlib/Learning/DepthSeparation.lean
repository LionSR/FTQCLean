/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth separation for ReLU networks (Telgarsky's sawtooth)

The *tent map* `tent x = 2 relu x - 4 relu (x - 1/2)` is a width-2 ReLU layer, so its `k`-fold
iterate `saw k` is a ReLU network of depth `k` and width `2`. It oscillates `2ᵏ` times:
`saw k (j / 2ᵏ) = j mod 2` (`DepthSeparation.saw_dyadic`).

A *shallow* network `shallow c a w b x = c + ∑_{i < m} aᵢ relu (wᵢ x + bᵢ)` (one hidden layer of
width `m`) is affine between its `m` breakpoints. Every crossing of the level `1/2` along an
increasing sequence needs a breakpoint between two consecutive samples, and each breakpoint
serves at most two such windows, so

* `DepthSeparation.alternations_le`: a shallow net of width `m` alternates around `1/2` along an
  increasing sequence `x₀ < x₁ < ⋯ < x_N` only if `N ≤ 2m + 1`;
* `DepthSeparation.width_lower_bound` (**Telgarsky 2016**): a shallow net approximating
  `saw k` within `1/2` at the dyadic points needs width `m ≥ (2ᵏ - 1)/2` — exponential in the
  depth of the narrow network it imitates.

## References

* M. Telgarsky, *Benefits of depth in neural networks*, COLT 2016, PMLR 49, 1517–1539.
* M. Telgarsky, *Representation benefits of deep feedforward networks*, arXiv:1509.08101 (2015).
-/

open Finset

namespace DepthSeparation

/-- The rectified linear unit. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- The tent map, a width-2 ReLU layer. -/
noncomputable def tent (x : ℝ) : ℝ := 2 * relu x - 4 * relu (x - 1 / 2)

theorem tent_of_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : tent x = 2 * x := by
  rw [tent, relu, relu, max_eq_left h0, max_eq_right (by linarith)]
  ring

theorem tent_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : tent x = 2 - 2 * x := by
  rw [tent, relu, relu, max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The sawtooth: a ReLU network of depth `k` and width `2`. -/
noncomputable def saw (k : ℕ) : ℝ → ℝ := tent^[k]

theorem saw_succ (k : ℕ) (x : ℝ) : saw (k + 1) x = saw k (tent x) :=
  Function.iterate_succ_apply tent k x

/-- **The sawtooth oscillates `2ᵏ` times**: `saw k (j / 2ᵏ) = j mod 2`. -/
theorem saw_dyadic : ∀ (k j : ℕ), j ≤ 2 ^ k → saw k (j / 2 ^ k) = ((j % 2 : ℕ) : ℝ)
  | 0, j, hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> simp [saw]
  | k + 1, j, hj => by
    have hM : (0 : ℝ) < 2 ^ k := by positivity
    rw [saw_succ]
    rcases le_or_gt j (2 ^ k) with h | h
    · have ht : tent (j / 2 ^ (k + 1)) = j / 2 ^ k := by
        rw [tent_of_le (by positivity)]
        · rw [pow_succ]; field_simp
        · rw [div_le_iff₀ (by positivity), pow_succ]
          have : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast h
          linarith
      rw [ht, saw_dyadic k j h]
    · have hj' : 2 ^ (k + 1) - j ≤ 2 ^ k := by rw [pow_succ]; omega
      have ht : tent (j / 2 ^ (k + 1)) = ((2 ^ (k + 1) - j : ℕ) : ℝ) / 2 ^ k := by
        rw [tent_of_ge, Nat.cast_sub hj, pow_succ]
        · push_cast
          field_simp
          ring
        · rw [le_div_iff₀ (by positivity), pow_succ]
          have : (2 ^ k : ℝ) ≤ j := by exact_mod_cast h.le
          linarith
      have hpar : (2 ^ (k + 1) - j) % 2 = j % 2 := by
        rw [pow_succ] at hj ⊢
        omega
      rw [ht, saw_dyadic k _ hj', hpar]

/-- A one-hidden-layer ReLU network of width `m`. -/
noncomputable def shallow {m : ℕ} (c : ℝ) (a w b : Fin m → ℝ) (x : ℝ) : ℝ :=
  c + ∑ i, a i * relu (w i * x + b i)

/-- `relu` is affine along a segment whose endpoints are not of strictly opposite signs. -/
theorem relu_mid {u v θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ¬u * v < 0) :
    relu ((1 - θ) * u + θ * v) = (1 - θ) * relu u + θ * relu v := by
  have key : (0 ≤ u ∧ 0 ≤ v) ∨ (u ≤ 0 ∧ v ≤ 0) := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · rcases hu.lt_or_eq with hu | hu
      · rcases hv.lt_or_eq with hv | hv
        · exact absurd (mul_neg_of_pos_of_neg hu hv) h
        · exact Or.inl ⟨hu.le, hv.ge⟩
      · exact Or.inr ⟨hu.ge, hv⟩
    · rcases hv.lt_or_eq with hv | hv
      · rcases hu.lt_or_eq with hu | hu
        · exact absurd (mul_neg_of_neg_of_pos hu hv) h
        · exact Or.inl ⟨hu.ge, hv.le⟩
      · exact Or.inr ⟨hu, hv.ge⟩
    · exact Or.inr ⟨hu, hv⟩
  rcases key with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have : 0 ≤ (1 - θ) * u + θ * v := by nlinarith
    rw [relu, relu, relu, max_eq_left this, max_eq_left hu, max_eq_left hv]
  · have : (1 - θ) * u + θ * v ≤ 0 := by nlinarith
    rw [relu, relu, relu, max_eq_right this, max_eq_right hu, max_eq_right hv]
    ring

/-- A shallow network is affine across a window in which no unit changes sign strictly. -/
theorem shallow_mid {m : ℕ} (c : ℝ) (a w b : Fin m → ℝ) {x y θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (h : ∀ i, ¬(w i * x + b i) * (w i * y + b i) < 0) :
    shallow c a w b ((1 - θ) * x + θ * y) =
      (1 - θ) * shallow c a w b x + θ * shallow c a w b y := by
  have hi : ∀ i, relu (w i * ((1 - θ) * x + θ * y) + b i) =
      (1 - θ) * relu (w i * x + b i) + θ * relu (w i * y + b i) := fun i => by
    rw [← relu_mid hθ0 hθ1 (h i)]
    congr 1
    ring
  have e : ∑ i, a i * relu (w i * ((1 - θ) * x + θ * y) + b i) =
      (1 - θ) * ∑ i, a i * relu (w i * x + b i) + θ * ∑ i, a i * relu (w i * y + b i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hi i]; ring
  unfold shallow
  rw [e]
  ring

/-- A finite set of naturals with all gaps below `2` has at most two elements. -/
theorem card_le_two_of_close {s : Finset ℕ} (h : ∀ j ∈ s, ∀ j' ∈ s, j' < j + 2) :
    s.card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hsub : s ⊆ {s.min' hne, s.min' hne + 1} := by
    intro j hj
    have h1 := s.min'_le j hj
    have h2 := h _ (s.min'_mem hne) j hj
    rw [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- **Shallow networks alternate few times**: if a width-`m` shallow network alternates
around `1/2` along `x₀ < x₁ < ⋯ < x_N`, then `N ≤ 2m + 1`. -/
theorem alternations_le {m N : ℕ} (c : ℝ) (a w b : Fin m → ℝ) {x : ℕ → ℝ} (hx : StrictMono x)
    (h0 : ∀ j ≤ N, j % 2 = 0 → shallow c a w b (x j) < 1 / 2)
    (h1 : ∀ j ≤ N, j % 2 = 1 → 1 / 2 < shallow c a w b (x j)) : N ≤ 2 * m + 1 := by
  set B : Fin m → Finset ℕ := fun i =>
    (range (N - 1)).filter fun j => (w i * x j + b i) * (w i * x (j + 2) + b i) < 0
  -- every window `[x j, x (j+2)]` contains a breakpoint
  have hcover : range (N - 1) ⊆ univ.biUnion B := by
    intro j hj
    rw [mem_range] at hj
    by_contra hnot
    simp only [mem_biUnion, mem_univ, true_and, B, mem_filter, mem_range, hj, not_exists]
      at hnot
    have hlt1 := hx (Nat.lt_succ_self j)
    have hlt2 := hx (Nat.lt_succ_self (j + 1))
    set θ := (x (j + 1) - x j) / (x (j + 2) - x j)
    have hd : 0 < x (j + 2) - x j := by linarith
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
    have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
    have hmid : x (j + 1) = (1 - θ) * x j + θ * x (j + 2) := by
      simp only [θ]
      field_simp
      ring
    have hg := shallow_mid c a w b hθ0 hθ1 (x := x j) (y := x (j + 2))
      fun i => hnot i
    rw [← hmid] at hg
    rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
    · have e0 := h0 j (by omega) hj2
      have e1 := h1 (j + 1) (by omega) (by omega)
      have e2 := h0 (j + 2) (by omega) (by omega)
      nlinarith
    · have e0 := h1 j (by omega) hj2
      have e1 := h0 (j + 1) (by omega) (by omega)
      have e2 := h1 (j + 2) (by omega) (by omega)
      nlinarith
  -- each unit serves at most two windows
  have hB : ∀ i, (B i).card ≤ 2 := by
    intro i
    refine card_le_two_of_close fun j hj j' hj' => ?_
    by_contra hge
    rw [not_lt] at hge
    simp only [B, mem_filter] at hj hj'
    set u : ℝ → ℝ := fun t => w i * t + b i
    have hxa : x j < x (j + 2) := hx (by omega)
    have hxb : x (j + 2) ≤ x j' := hx.monotone hge
    have hxc : x j' < x (j' + 2) := hx (by omega)
    have p1 := hj.2
    have p2 := hj'.2
    rcases le_total 0 (w i) with hw | hw
    · have o1 : w i * x j ≤ w i * x (j + 2) := mul_le_mul_of_nonneg_left hxa.le hw
      have o2 : w i * x (j + 2) ≤ w i * x j' := mul_le_mul_of_nonneg_left hxb hw
      have o3 : w i * x j' ≤ w i * x (j' + 2) := mul_le_mul_of_nonneg_left hxc.le hw
      have q1 : 0 < w i * x (j + 2) + b i := by nlinarith
      have q2 : 0 < w i * x j' + b i := by linarith
      nlinarith
    · have o1 : w i * x (j + 2) ≤ w i * x j := mul_le_mul_of_nonpos_left hxa.le hw
      have o2 : w i * x j' ≤ w i * x (j + 2) := mul_le_mul_of_nonpos_left hxb hw
      have o3 : w i * x (j' + 2) ≤ w i * x j' := mul_le_mul_of_nonpos_left hxc.le hw
      have q1 : w i * x (j + 2) + b i < 0 := by nlinarith
      have q2 : w i * x j' + b i < 0 := by linarith
      nlinarith
  have := (card_le_card hcover).trans card_biUnion_le
  rw [card_range] at this
  have hsum : ∑ i, (B i).card ≤ 2 * m := by
    calc ∑ i, (B i).card ≤ ∑ _i : Fin m, 2 := sum_le_sum fun i _ => hB i
      _ = 2 * m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-- **Telgarsky's depth separation.** A one-hidden-layer ReLU network approximating the
depth-`k`, width-`2` sawtooth within `1/2` at the dyadic points has width `m` with
`2ᵏ ≤ 2m + 1`. -/
theorem width_lower_bound {m k : ℕ} (c : ℝ) (a w b : Fin m → ℝ)
    (happrox : ∀ j : ℕ, j ≤ 2 ^ k →
      |shallow c a w b ((j : ℝ) / 2 ^ k) - saw k ((j : ℝ) / 2 ^ k)| < 1 / 2) :
    2 ^ k ≤ 2 * m + 1 := by
  have hM : (0 : ℝ) < 2 ^ k := by positivity
  refine alternations_le c a w b (x := fun j => (j : ℝ) / 2 ^ k)
    (fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) hM) ?_ ?_
  · intro j hj hj2
    have h := happrox j hj
    rw [saw_dyadic k j hj, hj2, Nat.cast_zero, sub_zero] at h
    exact (abs_lt.1 h).2
  · intro j hj hj2
    have h := happrox j hj
    rw [saw_dyadic k j hj, hj2, Nat.cast_one] at h
    linarith [(abs_lt.1 h).1]

end DepthSeparation
