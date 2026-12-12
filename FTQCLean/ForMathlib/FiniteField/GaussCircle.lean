/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Int.Interval

/-!
# The Gauss circle problem (elementary bound)

The number `count N` of lattice points `(a, b) ∈ ℤ²` with `a² + b² ≤ N` satisfies
`|count N - π N| ≤ 8 √N + 1`.

Counting column by column, `count N = ∑_{|a| ≤ √N} (2 ⌊√(N - a²)⌋ + 1)`. Each floor is within
`1` of `√(N - a²)`, and `∑_{1 ≤ a ≤ √N} √(N - a²)` is compared with
`∫₀^{√N} √(N - x²) dx = π N / 4` by monotonicity (mathlib's sum–integral comparison), the
quarter-disc area coming from `∫_{-1}^{1} √(1 - t²) dt = π / 2`.

## Main results

* `GaussCircle.integral_half`: `∫₀^{√N} √(N - x²) dx = π N / 4`.
* `GaussCircle.count_eq`: the column decomposition.
* `GaussCircle.abs_count_sub_le`: `|count N - π N| ≤ 8 √N + 1`.
-/

open Finset Real

namespace GaussCircle

variable (N : ℕ)

/-- The upper half circle profile `x ↦ √(N - x²)`. -/
noncomputable def f (x : ℝ) : ℝ := √(N - x ^ 2)

lemma continuous_f : Continuous (f N) := by
  unfold f; fun_prop

lemma integral_symm : ∫ x in -√(N : ℝ)..√N, f N x = π * N / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hR : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have h := intervalIntegral.integral_comp_mul_left (f N) (a := -1) (b := 1) hR.ne'
  have e : ∀ t : ℝ, f N (√N * t) = √N * √(1 - t ^ 2) := by
    intro t
    unfold f
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Real.sqrt_mul (Nat.cast_nonneg N)]
    ring_nf
  simp only [e, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, mul_neg,
    mul_one, smul_eq_mul] at h
  have h2 : ∫ x in -√(N : ℝ)..√N, f N x = √N * (√N * (π / 2)) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [h2, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  ring

lemma integral_half : ∫ x in (0 : ℝ)..√N, f N x = π * N / 4 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_f N).intervalIntegrable (μ := MeasureTheory.volume) (-√(N : ℝ)) 0)
    ((continuous_f N).intervalIntegrable (μ := MeasureTheory.volume) 0 √(N : ℝ))
  have hneg : ∫ x in -√(N : ℝ)..0, f N x = ∫ x in (0 : ℝ)..√N, f N x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := √(N : ℝ)) (f N)
    rw [neg_zero] at this
    rw [← this]
    congr 1
    ext x
    simp [f]
  rw [integral_symm, hneg] at hsplit
  linarith

lemma f_nonneg (x : ℝ) : 0 ≤ f N x := Real.sqrt_nonneg _

lemma f_le (x : ℝ) : f N x ≤ √N :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

lemma antitoneOn : AntitoneOn (f N) (Set.Icc 0 (0 + Nat.sqrt N)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Icc] at hx hy
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Sum–integral comparison: `π N / 4 - 2√N ≤ ∑_{1 ≤ i ≤ √N} √(N - i²) ≤ π N / 4`. -/
lemma sum_bounds :
    π * N / 4 - 2 * √N ≤ ∑ i ∈ range (Nat.sqrt N), f N (0 + ((i + 1 : ℕ) : ℝ)) ∧
      ∑ i ∈ range (Nat.sqrt N), f N (0 + ((i + 1 : ℕ) : ℝ)) ≤ π * N / 4 := by
  set M := Nat.sqrt N
  have hlo := (antitoneOn N).sum_le_integral
  have hhi := (antitoneOn N).integral_le_sum
  have hM : (M : ℝ) ≤ √N := Real.nat_sqrt_le_real_sqrt
  have hM1 : √(N : ℝ) < M + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_f N).intervalIntegrable (μ := MeasureTheory.volume) 0 (M : ℝ))
    ((continuous_f N).intervalIntegrable (μ := MeasureTheory.volume) (M : ℝ) √(N : ℝ))
  rw [integral_half] at hsplit
  have htail0 : 0 ≤ ∫ x in (M : ℝ)..√N, f N x :=
    intervalIntegral.integral_nonneg hM fun x _ => f_nonneg N x
  have htail1 : ∫ x in (M : ℝ)..√N, f N x ≤ √N := by
    have := intervalIntegral.integral_mono_on hM
      ((continuous_f N).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (intervalIntegrable_const (c := √(N : ℝ))) fun x _ => f_le N x
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have h0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hshift : ∑ i ∈ range M, f N (0 + i) =
      ∑ i ∈ range M, f N (0 + ((i + 1 : ℕ) : ℝ)) + f N 0 - f N M := by
    have h1 := sum_range_succ (fun i : ℕ => f N (0 + i)) M
    have h2 := sum_range_succ' (fun i : ℕ => f N (0 + i)) M
    simp only [zero_add, Nat.cast_zero] at h1 h2 ⊢
    linarith
  have hf0 : f N 0 = √N := by simp [f]
  rw [zero_add] at hlo hhi
  rw [hshift, hf0] at hhi
  have := f_nonneg N M
  constructor <;> linarith

lemma sq_le_iff_natAbs_le {a : ℤ} {K : ℕ} :
    a ^ 2 ≤ (K : ℤ) ↔ a.natAbs ≤ Nat.sqrt K := by
  rw [Nat.le_sqrt', ← Int.natAbs_sq]
  norm_cast

/-- The box `[-√N, √N]` of integers. -/
abbrev box : Finset ℤ := Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N)

lemma mem_box_of_sq_le {a : ℤ} (h : a ^ 2 ≤ (N : ℤ)) : a ∈ box N := by
  have := sq_le_iff_natAbs_le.mp h
  rw [mem_Icc]
  omega

/-- The number of lattice points `(a, b) ∈ ℤ²` with `a² + b² ≤ N`. -/
def count : ℕ := #{x ∈ box N ×ˢ box N | x.1 ^ 2 + x.2 ^ 2 ≤ (N : ℤ)}

/-- Every lattice point of the disc lies in the box, so `count` counts all of them. -/
lemma mem_count_iff (x : ℤ × ℤ) :
    x ∈ ({x ∈ box N ×ˢ box N | x.1 ^ 2 + x.2 ^ 2 ≤ (N : ℤ)} : Finset (ℤ × ℤ)) ↔
      x.1 ^ 2 + x.2 ^ 2 ≤ (N : ℤ) := by
  rw [mem_filter, mem_product]
  refine ⟨fun h => h.2, fun h => ⟨⟨mem_box_of_sq_le N ?_, mem_box_of_sq_le N ?_⟩, h⟩⟩ <;>
    nlinarith [sq_nonneg x.1, sq_nonneg x.2]

lemma card_col {K : ℕ} (hK : K ≤ N) : #{b ∈ box N | b ^ 2 ≤ (K : ℤ)} = 2 * Nat.sqrt K + 1 := by
  have hs := Nat.sqrt_le_sqrt hK
  have e : {b ∈ box N | b ^ 2 ≤ (K : ℤ)} = Icc (-(Nat.sqrt K : ℤ)) (Nat.sqrt K) := by
    ext b
    rw [mem_filter, mem_Icc, mem_Icc, sq_le_iff_natAbs_le]
    omega
  rw [e, Int.card_Icc]
  omega

lemma count_eq : count N = ∑ a ∈ box N, (2 * Nat.sqrt (N - a.natAbs ^ 2) + 1) := by
  unfold count
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [← card_filter]
  have ha2 : a.natAbs ^ 2 ≤ N := by
    rw [mem_Icc] at ha
    have : a.natAbs ≤ Nat.sqrt N := by omega
    exact Nat.le_sqrt'.mp this
  rw [← card_col N (Nat.sub_le N _)]
  congr 1
  refine filter_congr fun b _ => ?_
  have hc : ((N - a.natAbs ^ 2 : ℕ) : ℤ) = N - a ^ 2 := by
    rw [Nat.cast_sub ha2]; push_cast; rw [sq_abs]
  rw [hc]
  constructor <;> intro h <;> linarith

lemma sum_box (G : ℕ → ℝ) (M : ℕ) :
    ∑ a ∈ Icc (-(M : ℤ)) M, G a.natAbs = 2 * ∑ i ∈ range (M + 1), G i - G 0 := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    have e : Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Icc (-(M : ℤ)) M)) := by
      ext b; simp only [mem_insert, mem_Icc]; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ _ (M + 1)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

/-- **Gauss circle problem** (elementary bound): the number of lattice points in the disc of
radius `√N` is `π N + O(√N)`; explicitly `|#{a² + b² ≤ N} - π N| ≤ 8 √N + 1`. -/
theorem abs_count_sub_le : |(count N : ℝ) - π * N| ≤ 8 * √N + 1 := by
  set M := Nat.sqrt N with hMdef
  obtain ⟨hlo, hhi⟩ := sum_bounds N
  simp only [zero_add] at hlo hhi
  set S1 := ∑ i ∈ range M, f N ((i + 1 : ℕ) : ℝ)
  have hM : (M : ℝ) ≤ √N := Real.nat_sqrt_le_real_sqrt
  have hsum : ∑ a ∈ box N, f N (a.natAbs : ℝ) = √N + 2 * S1 := by
    rw [sum_box (fun i => f N i), sum_range_succ']
    simp only [Nat.cast_zero]
    have : f N 0 = √N := by simp [f]
    rw [this]
    ring
  have hcard : (#(box N) : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
    push_cast; ring
  have hterm : ∀ a ∈ box N, f N (a.natAbs : ℝ) - 1 ≤ (Nat.sqrt (N - a.natAbs ^ 2) : ℝ) ∧
      (Nat.sqrt (N - a.natAbs ^ 2) : ℝ) ≤ f N (a.natAbs : ℝ) := by
    intro a ha
    have ha2 : a.natAbs ^ 2 ≤ N := by
      rw [mem_Icc] at ha
      have : a.natAbs ≤ Nat.sqrt N := by omega
      exact Nat.le_sqrt'.mp this
    have hc : ((N - a.natAbs ^ 2 : ℕ) : ℝ) = N - (a.natAbs : ℝ) ^ 2 := by
      rw [Nat.cast_sub ha2]; push_cast; ring
    have h1 := Real.nat_sqrt_le_real_sqrt (a := N - a.natAbs ^ 2)
    have h2 := Real.real_sqrt_lt_nat_sqrt_succ (a := N - a.natAbs ^ 2)
    rw [hc] at h1 h2
    unfold f
    constructor <;> linarith
  have hcount : (count N : ℝ) = ∑ a ∈ box N, (2 * (Nat.sqrt (N - a.natAbs ^ 2) : ℝ) + 1) := by
    rw [count_eq]; push_cast; rfl
  have hup : (count N : ℝ) ≤ 2 * (√N + 2 * S1) + (2 * M + 1) := by
    have := sum_le_sum (s := box N) fun (a : ℤ) ha => (by linarith [(hterm a ha).2] :
      2 * (Nat.sqrt (N - a.natAbs ^ 2) : ℝ) + 1 ≤ 2 * f N (a.natAbs : ℝ) + 1)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at this hcount
    rw [hsum, hcard] at this
    rw [hcount]; linarith
  have hdn : 2 * (√N + 2 * S1) - (2 * M + 1) ≤ (count N : ℝ) := by
    have := sum_le_sum (s := box N) fun (a : ℤ) ha => (by linarith [(hterm a ha).1] :
      2 * f N (a.natAbs : ℝ) - 1 ≤ 2 * (Nat.sqrt (N - a.natAbs ^ 2) : ℝ) + 1)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      mul_one] at this hcount
    rw [hsum, hcard] at this
    rw [hcount]; linarith
  rw [abs_le]
  constructor <;> nlinarith

end GaussCircle
