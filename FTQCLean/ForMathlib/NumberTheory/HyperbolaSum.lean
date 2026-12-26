/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Partial sums of Dirichlet series at `s = 1` with an explicit rate

For a sequence `a` whose partial sums `A(x) = ∑_{1 ≤ n ≤ x} a n` are bounded by `K`, the partial
sums of `∑ a n / n` converge with `|∑_{n ≤ x} a n / n - L| ≤ 2K/(x+1)` (Abel summation,
`exists_abs_psum_div_sub_le`). For two such sequences, the partial sums of the Dirichlet
convolution `∑_{n ≤ t} (a ⋆ b)(n)/n` converge to `L_a L_b` with error
`O(1/√t)` (Dirichlet's hyperbola method, `abs_sum_convolution_div_sub_le`).
-/

namespace HyperbolaSum

open Finset Filter Topology

/-- The partial sum `∑_{1 ≤ n ≤ x} a n`. -/
def psum (a : ℕ → ℝ) (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, a n

theorem psum_zero (a : ℕ → ℝ) : psum a 0 = 0 := by simp [psum]

theorem psum_succ (a : ℕ → ℝ) (x : ℕ) : psum a (x + 1) = psum a x + a (x + 1) := by
  rw [psum, psum, sum_Icc_succ_top (by omega)]

/-- The Abel summation invariant. -/
theorem abs_abel_le {a : ℕ → ℝ} {K : ℝ} (hK : ∀ x, |psum a x| ≤ K) (x : ℕ) :
    ∀ y, x ≤ y → |psum (fun n => a n / n) y - psum (fun n => a n / n) x -
      psum a y / (y + 1) + psum a x / (x + 1)| ≤ K * (1 / (x + 1) - 1 / (y + 1)) := by
  intro y hxy
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ y hxy ih =>
    have hy : (0 : ℝ) < y + 1 := by positivity
    have key : psum (fun n => a n / n) (y + 1) - psum (fun n => a n / n) x -
        psum a (y + 1) / ((y + 1 : ℕ) + 1) + psum a x / (x + 1) =
        (psum (fun n => a n / n) y - psum (fun n => a n / n) x - psum a y / (y + 1) +
          psum a x / (x + 1)) + psum a (y + 1) * (1 / (y + 1) - 1 / (y + 2)) := by
      rw [psum_succ, psum_succ a]
      push_cast
      field_simp
      ring
    rw [key]
    have hδ : 0 ≤ 1 / ((y : ℝ) + 1) - 1 / (y + 2) := by
      rw [sub_nonneg]
      gcongr
      linarith
    calc _ ≤ _ + |psum a (y + 1) * (1 / (y + 1) - 1 / (y + 2))| := abs_add_le _ _
      _ ≤ K * (1 / (x + 1) - 1 / (y + 1)) + K * (1 / (y + 1) - 1 / (y + 2)) := by
          gcongr
          rw [abs_mul, abs_of_nonneg hδ]
          exact mul_le_mul_of_nonneg_right (hK _) hδ
      _ = K * (1 / (x + 1) - 1 / ((y + 1 : ℕ) + 1)) := by push_cast; ring

/-- **Abel summation.** If the partial sums of `a` are bounded by `K`, the partial sums of
`∑ a n / n` move by at most `2K/(x+1)` after `x`. -/
theorem abs_psum_div_sub_le {a : ℕ → ℝ} {K : ℝ} (hK : ∀ x, |psum a x| ≤ K) {x y : ℕ}
    (hxy : x ≤ y) :
    |psum (fun n => a n / n) y - psum (fun n => a n / n) x| ≤ 2 * K / (x + 1) := by
  have h := abs_abel_le hK x y hxy
  have hx : (0 : ℝ) < x + 1 := by positivity
  have hy : (0 : ℝ) < y + 1 := by positivity
  have h1 : |psum a y / (y + 1)| ≤ K / (y + 1) := by
    rw [abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right (hK y) hy.le
  have h2 : |psum a x / (x + 1)| ≤ K / (x + 1) := by
    rw [abs_div, abs_of_pos hx]
    exact div_le_div_of_nonneg_right (hK x) hx.le
  set E := psum (fun n => a n / n) y - psum (fun n => a n / n) x - psum a y / (y + 1) +
    psum a x / (x + 1)
  have e : psum (fun n => a n / n) y - psum (fun n => a n / n) x =
      E + psum a y / (y + 1) - psum a x / (x + 1) := by
    simp only [E]
    ring
  rw [e]
  calc _ ≤ |E + psum a y / (y + 1)| + |psum a x / (x + 1)| := abs_sub _ _
    _ ≤ |E| + |psum a y / (y + 1)| + |psum a x / (x + 1)| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ K * (1 / (x + 1) - 1 / (y + 1)) + K / (y + 1) + K / (x + 1) := by gcongr
    _ = 2 * K / (x + 1) := by ring

/-- The partial sums of `∑ a n / n` converge, at rate `2K/(x+1)`. -/
theorem exists_abs_psum_div_sub_le {a : ℕ → ℝ} {K : ℝ} (hK : ∀ x, |psum a x| ≤ K) :
    ∃ L : ℝ, ∀ x : ℕ, |psum (fun n => a n / n) x - L| ≤ 2 * K / (x + 1) := by
  set P := psum (fun n => a n / n)
  have hc : CauchySeq P := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 4 * K * (1 / ((N : ℝ) + 1))) ?_ ?_
    · intro n m N hn hm
      rw [Real.dist_eq]
      have h1 := abs_psum_div_sub_le hK hn
      have h2 := abs_psum_div_sub_le hK hm
      calc |P n - P m| = |(P n - P N) - (P m - P N)| := by ring_nf
        _ ≤ |P n - P N| + |P m - P N| := abs_sub _ _
        _ ≤ 2 * K / (N + 1) + 2 * K / (N + 1) := add_le_add h1 h2
        _ = _ := by ring
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (4 * K)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun x => ?_⟩
  have ht : Tendsto (fun y => |P y - P x|) atTop (𝓝 |L - P x|) :=
    (hL.sub_const _).abs
  rw [abs_sub_comm]
  exact le_of_tendsto ht (eventually_atTop.2 ⟨x, fun y hy => abs_psum_div_sub_le hK hy⟩)

/-- The partial sums of a Dirichlet convolution, as a sum over `d` of `f d` times a partial sum
of `g`. -/
theorem sum_convolution_eq (f g : ℕ → ℝ) (t : ℕ) :
    ∑ n ∈ Icc 1 t, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 =
      ∑ d ∈ Icc 1 t, f d * psum g (t / d) := by
  simp only [psum, mul_sum]
  rw [← sum_biUnion, sum_sigma']
  · refine sum_nbij' (fun x => ⟨x.1, x.2⟩) (fun y => (y.1, y.2)) ?_ ?_ (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro x hx
      simp only [mem_biUnion, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨n, ⟨hn1, hnt⟩, hxn, hn0⟩ := hx
      have h1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h => by simp [h] at hxn; omega
      have h2 : 1 ≤ x.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hxn; omega
      simp only [mem_sigma, mem_Icc]
      refine ⟨⟨h1, ?_⟩, h2, ?_⟩
      · calc x.1 ≤ x.1 * x.2 := Nat.le_mul_of_pos_right _ h2
          _ ≤ t := hxn ▸ hnt
      · rw [Nat.le_div_iff_mul_le h1, mul_comm]
        omega
    · intro y hy
      simp only [mem_sigma, mem_Icc] at hy
      obtain ⟨⟨h1, _⟩, h2, h3⟩ := hy
      rw [Nat.le_div_iff_mul_le h1] at h3
      simp only [mem_biUnion, mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨y.1 * y.2, ⟨Nat.one_le_iff_ne_zero.2 (by positivity), by rw [mul_comm]; exact h3⟩,
        rfl, by positivity⟩
  · intro m _ n _ hmn
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    rw [Nat.mem_divisorsAntidiagonal] at h1 h2
    exact hmn (h1.1.symm.trans h2.1)

/-- **Dirichlet's hyperbola method.** With `s = ⌊√t⌋`, the pairs `d e ≤ t` are those with
`d ≤ s` or `e ≤ s`. -/
theorem sum_mul_psum_eq (f g : ℕ → ℝ) (t : ℕ) :
    ∑ d ∈ Icc 1 t, f d * psum g (t / d) =
      ∑ d ∈ Icc 1 (Nat.sqrt t), f d * psum g (t / d) +
        ∑ e ∈ Icc 1 (Nat.sqrt t), g e * psum f (t / e) -
          psum f (Nat.sqrt t) * psum g (Nat.sqrt t) := by
  set s := Nat.sqrt t
  have hst : s ≤ t := Nat.sqrt_le_self t
  have hss : s * s ≤ t := Nat.sqrt_le t
  have hlt : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
  have hsplit : Icc 1 t = Icc 1 s ∪ Ioc s t := by
    ext d
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 1 s) (Ioc s t) := by
    rw [disjoint_left]
    intro d h1 h2
    rw [mem_Icc] at h1
    rw [mem_Ioc] at h2
    omega
  rw [hsplit, sum_union hdisj]
  have hlarge : ∑ d ∈ Ioc s t, f d * psum g (t / d) =
      ∑ e ∈ Icc 1 s, g e * (psum f (t / e) - psum f s) := by
    simp only [psum, mul_sum]
    rw [sum_comm' (t' := Icc 1 s) (s' := fun e => Ioc s (t / e))]
    · refine sum_congr rfl fun e he => ?_
      rw [mem_Icc] at he
      have hse : s ≤ t / e := by
        rw [Nat.le_div_iff_mul_le he.1]
        nlinarith
      have hI : Icc 1 (t / e) = Icc 1 s ∪ Ioc s (t / e) := by
        ext d
        simp only [mem_union, mem_Icc, mem_Ioc]
        omega
      rw [hI, sum_union (by
        rw [disjoint_left]
        intro d h1 h2
        rw [mem_Icc] at h1
        rw [mem_Ioc] at h2
        omega)]
      rw [add_sub_cancel_left, mul_sum]
      exact sum_congr rfl fun d _ => by ring
    · intro d e
      simp only [mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨hsd, hdt⟩, he1, het⟩
        have hd1 : 0 < d := by omega
        rw [Nat.le_div_iff_mul_le hd1] at het
        have hes : e ≤ s := by
          by_contra h
          push Not at h
          have : (s + 1) * (s + 1) ≤ e * d := Nat.mul_le_mul h hsd
          omega
        exact ⟨⟨hsd, by rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact het⟩, he1, hes⟩
      · rintro ⟨⟨hsd, hdt⟩, he1, hes⟩
        rw [Nat.le_div_iff_mul_le (by omega)] at hdt
        refine ⟨⟨hsd, ?_⟩, he1, ?_⟩
        · nlinarith
        · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
          exact hdt
  rw [hlarge, mul_comm (psum f s)]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  simp only [psum]
  ring

theorem abs_div_mul_tail_le {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {G L c : ℝ} {t d : ℕ}
    (hd : 1 ≤ d) (hc : 0 ≤ c) (h : |G - L| ≤ c / ((t / d : ℕ) + 1)) (ht : 1 ≤ t) :
    |a d / d * (G - L)| ≤ c / t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlt : (t : ℝ) ≤ d * ((t / d : ℕ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ t (by omega)).le
  rw [abs_mul, abs_div, abs_of_pos hd']
  calc |a d| / d * |G - L| ≤ 1 / d * (c / ((t / d : ℕ) + 1)) := by
        gcongr
        exact ha d
    _ = c / (d * ((t / d : ℕ) + 1)) := by field_simp
    _ ≤ c / t := div_le_div_of_nonneg_left hc ht' hlt

/-- **Rate for the hyperbola method.** If `|a|, |b| ≤ 1` and the partial sums of `∑ a n / n`,
`∑ b n / n` approach `L_a`, `L_b` at rates `c_a/(x+1)`, `c_b/(x+1)`, then the partial sums of
`∑ (a ⋆ b)(n)/n` approach `L_a L_b` at rate `(c_a + c_b + c_a c_b)/√t`. -/
theorem abs_sum_convolution_div_sub_le {a b : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1)
    (hb : ∀ n, |b n| ≤ 1) {La Lb ca cb : ℝ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hLa : ∀ x : ℕ, |psum (fun n => a n / n) x - La| ≤ ca / (x + 1))
    (hLb : ∀ x : ℕ, |psum (fun n => b n / n) x - Lb| ≤ cb / (x + 1)) {t : ℕ} (ht : 1 ≤ t) :
    |∑ n ∈ Icc 1 t, (∑ x ∈ n.divisorsAntidiagonal, a x.1 * b x.2) / n - La * Lb| ≤
      (ca + cb + ca * cb) / Real.sqrt t := by
  set f : ℕ → ℝ := fun n => a n / n
  set g : ℕ → ℝ := fun n => b n / n
  set s := Nat.sqrt t
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht'
  have hs : (s : ℝ) ≤ Real.sqrt t := Real.nat_sqrt_le_real_sqrt
  have hs1 : Real.sqrt t < s + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hconv : ∑ n ∈ Icc 1 t, (∑ x ∈ n.divisorsAntidiagonal, a x.1 * b x.2) / n =
      ∑ n ∈ Icc 1 t, ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 := by
    refine sum_congr rfl fun n hn => ?_
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.1]
    simp only [f, g]
    push_cast
    rw [div_mul_div_comm]
  rw [hconv, sum_convolution_eq, sum_mul_psum_eq]
  have hid : ∑ d ∈ Icc 1 s, f d * psum g (t / d) + ∑ e ∈ Icc 1 s, g e * psum f (t / e) -
      psum f s * psum g s - La * Lb =
      ∑ d ∈ Icc 1 s, f d * (psum g (t / d) - Lb) + ∑ e ∈ Icc 1 s, g e * (psum f (t / e) - La) -
        (psum f s - La) * (psum g s - Lb) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    simp only [psum]
    ring
  rw [hid]
  have h1 : |∑ d ∈ Icc 1 s, f d * (psum g (t / d) - Lb)| ≤ s * (cb / t) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Icc 1 s, cb / (t : ℝ) := sum_le_sum fun d hd =>
          abs_div_mul_tail_le ha (mem_Icc.1 hd).1 hcb (hLb _) ht
      _ = _ := by simp
  have h2 : |∑ e ∈ Icc 1 s, g e * (psum f (t / e) - La)| ≤ s * (ca / t) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ e ∈ Icc 1 s, ca / (t : ℝ) := sum_le_sum fun e he =>
          abs_div_mul_tail_le hb (mem_Icc.1 he).1 hca (hLa _) ht
      _ = _ := by simp
  have h3 : |(psum f s - La) * (psum g s - Lb)| ≤ ca * cb / t := by
    rw [abs_mul]
    have hs1' : (t : ℝ) ≤ (s + 1) * (s + 1) := by
      have := Real.mul_self_sqrt ht'.le
      nlinarith
    calc |psum f s - La| * |psum g s - Lb| ≤ ca / (s + 1) * (cb / (s + 1)) :=
          mul_le_mul (hLa s) (hLb s) (abs_nonneg _) (by positivity)
      _ = ca * cb / ((s + 1) * (s + 1)) := by rw [div_mul_div_comm]
      _ ≤ ca * cb / t := div_le_div_of_nonneg_left (by positivity) ht' hs1'
  have hst : (s : ℝ) / t ≤ 1 / Real.sqrt t := by
    rw [div_le_div_iff₀ ht' hsq, one_mul]
    calc (s : ℝ) * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := by gcongr
      _ = t := Real.mul_self_sqrt ht'.le
  have hst2 : 1 / (t : ℝ) ≤ 1 / Real.sqrt t := by
    apply one_div_le_one_div_of_le hsq
    calc Real.sqrt t ≤ Real.sqrt t * Real.sqrt t := by
          have : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 (by exact_mod_cast ht)
          nlinarith
      _ = t := Real.mul_self_sqrt ht'.le
  calc _ ≤ |∑ d ∈ Icc 1 s, f d * (psum g (t / d) - Lb) +
          ∑ e ∈ Icc 1 s, g e * (psum f (t / e) - La)| +
        |(psum f s - La) * (psum g s - Lb)| := abs_sub _ _
    _ ≤ s * (cb / t) + s * (ca / t) + ca * cb / t := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = (ca + cb) * (s / t) + ca * cb * (1 / t) := by ring
    _ ≤ (ca + cb) * (1 / Real.sqrt t) + ca * cb * (1 / Real.sqrt t) := by gcongr
    _ = _ := by ring

end HyperbolaSum
