/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.ReLUInterpolation
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Universal approximation by shallow ReLU networks in one dimension

**Theorem** (`UniversalApprox.universal`). Every continuous `f : [a, b] → ℝ` is a uniform limit
of one-hidden-layer ReLU networks: for every `ε > 0` there is a width `m` and a network
`x ↦ y₀ + s₀ (x - c₀) + ∑_{j < m} (s_{j+1} - s_j) ReLU(x - c_{j+1})` within `ε` of `f` on
`[a, b]`.

**Proof.** `f` is uniformly continuous on the compact interval. On a grid of mesh below the
modulus of continuity, take the network interpolating `f` at the grid points
(`ReLUInterpolation.interpolate`); on each cell it is a convex combination of the two endpoint
values (`UniversalApprox.net_eq_convex`), both within `ε` of `f(x)`.

## References

* G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Math. Control Signals
  Systems 2 (1989), 303–314.
* M. Leshno, V. Ya. Lin, A. Pinkus, S. Schocken, *Multilayer feedforward networks with a
  nonpolynomial activation function can approximate any function*, Neural Netw. 6 (1993).
-/

open Finset Set ReLUInterpolation

namespace UniversalApprox

/-- The interpolating network is, on each cell, a convex combination of the endpoint values. -/
theorem net_eq_convex {b : ℕ → ℝ} (hb : StrictMono b) (y : ℕ → ℝ) (m : ℕ) {k : ℕ} (hk : k ≤ m)
    {x : ℝ} (hx0 : b k ≤ x) (hx1 : x ≤ b (k + 1)) :
    let lam := (x - b k) / (b (k + 1) - b k)
    net (y 0) b (fun j => (y (j + 1) - y j) / (b (j + 1) - b j)) m x =
      (1 - lam) * y k + lam * y (k + 1) := by
  intro lam
  have hpos : 0 < b (k + 1) - b k := sub_pos.2 (hb (Nat.lt_succ_self k))
  rw [net_eq _ hb.monotone _ hk hx0 fun _ => hx1]
  have hs : ∀ j, (y (j + 1) - y j) / (b (j + 1) - b j) * (b (j + 1) - b j) = y (j + 1) - y j :=
    fun j => div_mul_cancel₀ _ (sub_pos.2 (hb (Nat.lt_succ_self j))).ne'
  simp only [hs, sum_range_sub]
  simp only [lam]
  field_simp
  ring

/-- **Universal approximation in one dimension.** -/
theorem universal {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ (m : ℕ) (y₀ : ℝ) (c s : ℕ → ℝ), ∀ x ∈ Icc a b, |net y₀ c s m x - f x| < ε := by
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  set h := (b - a) / (m + 1) with hh
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hpos : 0 < h := div_pos (by linarith) hm1
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hm1]
    rw [div_lt_iff₀ hδ] at hm
    nlinarith
  set c : ℕ → ℝ := fun k => a + k * h
  have hc : StrictMono c := fun i j hij => by
    simp only [c]
    have : (i : ℝ) < j := by exact_mod_cast hij
    nlinarith
  have hcmem : ∀ k ≤ m + 1, c k ∈ Icc a b := fun k hk => by
    simp only [c, Set.mem_Icc]
    have hk' : (k : ℝ) ≤ m + 1 := by exact_mod_cast hk
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have : (k : ℝ) * h ≤ (m + 1) * h := mul_le_mul_of_nonneg_right hk' hpos.le
      rw [hh, mul_div_cancel₀ _ hm1.ne'] at this
      linarith
  refine ⟨m, f (c 0), c, fun j => (f (c (j + 1)) - f (c j)) / (c (j + 1) - c j), fun x hx => ?_⟩
  obtain ⟨hxa, hxb⟩ := hx
  -- locate the cell containing `x`
  set t := (x - a) / h
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have htm : t ≤ m + 1 := by
    rw [div_le_iff₀ hpos, hh, mul_div_cancel₀ _ hm1.ne']
    linarith
  set k := min ⌊t⌋₊ m
  have hkm : k ≤ m := min_le_right _ _
  have hkt : (k : ℝ) ≤ t := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht0)
  have htk : t ≤ k + 1 := by
    rcases le_total ⌊t⌋₊ m with hle | hle
    · have : k = ⌊t⌋₊ := min_eq_left hle
      rw [this]
      exact (Nat.lt_floor_add_one t).le
    · have : k = m := min_eq_right hle
      rw [this]
      exact htm
  have hx0 : c k ≤ x := by
    simp only [c]
    have := mul_le_mul_of_nonneg_right hkt hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  have hx1 : x ≤ c (k + 1) := by
    simp only [c]
    have := mul_le_mul_of_nonneg_right htk hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    push_cast
    linarith
  have key := net_eq_convex hc (fun k => f (c k)) m hkm hx0 hx1
  simp only at key
  rw [key]
  set lam := (x - c k) / (c (k + 1) - c k)
  have hcell : c (k + 1) - c k = h := by simp only [c]; push_cast; ring
  have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by rw [hcell]; exact hpos.le)
  have hl1 : lam ≤ 1 := by rw [div_le_one (by rw [hcell]; exact hpos)]; linarith
  have hxmem : x ∈ Icc a b := ⟨hxa, hxb⟩
  have e0 : |f (c k) - f x| < ε := by
    have := hfδ (c k) (hcmem k (by omega)) x hxmem (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith)
    rwa [Real.dist_eq] at this
  have e1 : |f (c (k + 1)) - f x| < ε := by
    have := hfδ (c (k + 1)) (hcmem (k + 1) (by omega)) x hxmem (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith)
    rwa [Real.dist_eq] at this
  have : (1 - lam) * f (c k) + lam * f (c (k + 1)) - f x =
      (1 - lam) * (f (c k) - f x) + lam * (f (c (k + 1)) - f x) := by ring
  rw [this]
  calc |(1 - lam) * (f (c k) - f x) + lam * (f (c (k + 1)) - f x)|
      ≤ |(1 - lam) * (f (c k) - f x)| + |lam * (f (c (k + 1)) - f x)| := abs_add_le _ _
    _ = (1 - lam) * |f (c k) - f x| + lam * |f (c (k + 1)) - f x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hl0]
    _ < ε := by
        rcases eq_or_lt_of_le hl0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith

end UniversalApprox
