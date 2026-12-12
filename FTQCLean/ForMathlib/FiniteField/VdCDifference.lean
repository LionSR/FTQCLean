/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WeylCriterion
import FTQCLean.ForMathlib.Combinatorics.VanDerCorput

/-!
# van der Corput's difference theorem

If for every `m ≥ 1` the difference sequence `n ↦ x (n + m) - x n` is equidistributed in
`ℝ/ℤ`, then `x` itself is equidistributed.

Proof: by Weyl's criterion it suffices to show `(1/N) ∑_{n<N} e(k x n) → 0` for `k ≠ 0`.
van der Corput's inequality (`VanDerCorput.van_der_corput`) with window `H` and the
identification of the autocorrelations `c(±m)` with the difference sums
`D m (N - m) = ∑_{n < N - m} e(k (x (n + m) - x n))` give
`|avg_N|² ≤ (N + H - 1)/N · (1/H) · (1 + ∑_{0 < |h| < H} |D_{|h|}|/N)`,
whose right side tends to `1/H`. Since `H` is arbitrary the averages tend to `0`.

## Main results

* `VdCDifference.key`: the van der Corput bound for Weyl averages.
* `VdCDifference.equidistributed_of_diff`: van der Corput's difference theorem.
-/

open MeasureTheory Filter Topology Finset AddCircle ComplexConjugate

namespace VdCDifference

local notation "𝕋" => AddCircle (1 : ℝ)

open WeylCriterion

variable (x : ℕ → 𝕋) (k : ℤ) (N : ℕ)

/-- The truncated sequence `z n = e(k x n)` for `0 ≤ n < N`, zero elsewhere. -/
noncomputable def z (n : ℤ) : ℂ := if 0 ≤ n ∧ n < N then fourier k (x n.toNat) else 0

/-- The difference sums `D m M = ∑_{n < M} e(k (x (n + m) - x n))`. -/
noncomputable def D (m M : ℕ) : ℂ := ∑ n ∈ range M, fourier k (x (n + m) - x n)

lemma supported : VanDerCorput.Supported (z x k N) N := by
  intro n hn
  exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))

lemma z_nat {n : ℕ} (hn : n < N) : z x k N n = fourier k (x n) := by
  rw [z, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Int.toNat_natCast]

lemma z_nat_of_le {n : ℕ} (hn : N ≤ n) : z x k N n = 0 :=
  ite_eq_right_of_eq_false _ _ (eq_false (by omega))

lemma sum_Ico_eq (f : ℤ → ℂ) : ∑ n ∈ Ico (0 : ℤ) N, f n = ∑ n ∈ range N, f n := by
  refine sum_nbij' (fun n => n.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    omega
  · intro n _
    simp
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    rw [Int.toNat_of_nonneg hn.1]

lemma sum_z : ∑ n ∈ Ico (0 : ℤ) N, z x k N n = ∑ n ∈ range N, fourier k (x n) := by
  rw [sum_Ico_eq]
  exact sum_congr rfl fun n hn => z_nat x k N (mem_range.1 hn)

lemma c_nat (m : ℕ) : VanDerCorput.c (z x k N) N m = D x k m (N - m) := by
  rw [VanDerCorput.c, sum_Ico_eq]
  rcases le_or_gt m N with hm | hm
  · have e : N = (N - m) + m := by omega
    rw [e, sum_range_add, Nat.add_sub_cancel]
    have h0 : ∑ j ∈ range m, z x k (N - m + m) (((N - m + j : ℕ) : ℤ) + m) *
        conj (z x k (N - m + m) ((N - m + j : ℕ) : ℤ)) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [← Nat.cast_add, z_nat_of_le _ _ _ (by omega), zero_mul]
    rw [h0, add_zero, D]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [← Nat.cast_add, z_nat _ _ _ (by omega), z_nat _ _ _ (by omega),
      fourier_sub_apply]
  · rw [Nat.sub_eq_zero_of_le hm.le, D, sum_range_zero]
    refine sum_eq_zero fun n hn => ?_
    rw [mem_range] at hn
    rw [← Nat.cast_add, z_nat_of_le _ _ _ (by omega), zero_mul]

lemma c_neg_nat (m : ℕ) :
    VanDerCorput.c (z x k N) N (-(m : ℤ)) = conj (D x k m (N - m)) := by
  rw [VanDerCorput.c, sum_Ico_eq]
  rcases le_or_gt m N with hm | hm
  · have e : N = m + (N - m) := by omega
    rw [e, sum_range_add, Nat.add_sub_cancel_left]
    have h0 : ∑ j ∈ range m, z x k (m + (N - m)) ((j : ℤ) + -(m : ℤ)) *
        conj (z x k (m + (N - m)) j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hj
      rw [z, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_mul]
    rw [h0, zero_add, D, map_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have e2 : (((m + n : ℕ) : ℤ) + -(m : ℤ)) = (n : ℤ) := by push_cast; ring
    rw [e2, z_nat _ _ _ (by omega), z_nat _ _ _ (by omega), fourier_sub_apply, map_mul,
      Complex.conj_conj, add_comm n m, mul_comm]
  · rw [Nat.sub_eq_zero_of_le hm.le, D, sum_range_zero, map_zero]
    refine sum_eq_zero fun n hn => ?_
    rw [mem_range] at hn
    rw [z, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), zero_mul]

lemma norm_c (h : ℤ) :
    ‖VanDerCorput.c (z x k N) N h‖ = ‖D x k h.natAbs (N - h.natAbs)‖ := by
  rcases Int.eq_nat_or_neg h with ⟨m, rfl | rfl⟩
  · rw [c_nat, Int.natAbs_natCast]
  · rw [c_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, Complex.norm_conj]

lemma D_zero : D x k 0 N = N := by
  simp [D]

lemma avg_eq : avg x (fourier k) N = (∑ n ∈ Ico (0 : ℤ) N, z x k N n) / N := by
  rw [sum_z]
  rfl

/-- The van der Corput bound for the Weyl average. -/
lemma key (hN : 0 < N) {H : ℕ} (hH : 1 ≤ H) :
    ‖avg x (fourier k) N‖ ^ 2 ≤ (N + H - 1) / N * (1 / H) *
      (1 + ∑ h ∈ (Ioo (-(H : ℤ)) H).erase 0, ‖D x k h.natAbs (N - h.natAbs)‖ / N) := by
  have hv := VanDerCorput.van_der_corput H (supported x k N) hH
  set S := ∑ n ∈ Ico (0 : ℤ) N, z x k N n
  set T := ∑ h ∈ (Ioo (-(H : ℤ)) H).erase 0, ‖D x k h.natAbs (N - h.natAbs)‖
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℤ) ∈ Ioo (-(H : ℤ)) H := mem_Ioo.2 ⟨by omega, by omega⟩
  have hsum : ∑ h ∈ Ioo (-(H : ℤ)) H, ((H : ℝ) - |(h : ℝ)|) * ‖VanDerCorput.c (z x k N) N h‖ ≤
      H * (N + T) := by
    calc _ ≤ ∑ h ∈ Ioo (-(H : ℤ)) H, (H : ℝ) * ‖D x k h.natAbs (N - h.natAbs)‖ := by
          refine sum_le_sum fun h _ => ?_
          rw [norm_c]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (h : ℝ)]) (norm_nonneg _)
      _ = H * (N + T) := by
          rw [← mul_sum, ← add_sum_erase _ _ h0, Int.natAbs_zero, Nat.sub_zero, D_zero,
            Complex.norm_natCast]
  have h1 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (N + H - 1) * (H * (N + T)) :=
    hv.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  have e : (N + H - 1) / N * (1 / H) *
      (1 + ∑ h ∈ (Ioo (-(H : ℤ)) H).erase 0, ‖D x k h.natAbs (N - h.natAbs)‖ / N) =
      (N + H - 1) * (H * (N + T)) / (H ^ 2 * N ^ 2) := by
    rw [← sum_div]
    field_simp
    rfl
  rw [e, le_div_iff₀ (by positivity), avg_eq, norm_div, Complex.norm_natCast]
  have e2 : (‖S‖ / N) ^ 2 * (H ^ 2 * N ^ 2) = H ^ 2 * ‖S‖ ^ 2 := by
    field_simp
  rw [e2]
  exact h1

/-- **van der Corput's difference theorem**: if every difference sequence
`n ↦ x (n + m) - x n` (`m ≥ 1`) is equidistributed, then so is `x`. -/
theorem equidistributed_of_diff
    (hx : ∀ m : ℕ, 1 ≤ m → Equidistributed fun n => x (n + m) - x n) :
    Equidistributed x := by
  rw [equidistributed_iff]
  intro k hk
  have hD : ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N : ℕ => ‖D x k m (N - m)‖ / N) atTop (𝓝 0) := by
    intro m hm
    have h := (((equidistributed_iff _).1 (hx m hm) k hk).comp (tendsto_sub_atTop_nat m)).norm
    rw [norm_zero] at h
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) h
    rcases Nat.eq_zero_or_pos (N - m) with h0 | h0
    · rw [h0, D, sum_range_zero, norm_zero, zero_div]
      exact norm_nonneg _
    · rw [Function.comp_apply, avg, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast h0)
        (by exact_mod_cast Nat.sub_le N m)
  have hR : ∀ H : ℕ, 1 ≤ H → Tendsto (fun N : ℕ => (N + H - 1 : ℝ) / N * (1 / H) *
      (1 + ∑ h ∈ (Ioo (-(H : ℤ)) H).erase 0, ‖D x k h.natAbs (N - h.natAbs)‖ / N)) atTop
      (𝓝 (1 / H)) := by
    intro H _
    have h1 : Tendsto (fun N : ℕ => (N + H - 1 : ℝ) / N) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (H : ℝ) - 1)).div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp
      ring
    have h2 := tendsto_finsetSum ((Ioo (-(H : ℤ)) H).erase 0)
      (fun h hh => hD h.natAbs (Int.natAbs_pos.2 (mem_erase.1 hh).1))
    rw [sum_const_zero] at h2
    have h3 := (h1.mul (tendsto_const_nhds (x := 1 / (H : ℝ)))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add h2)
    rwa [one_mul, add_zero, mul_one] at h3
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε ^ 2 by positivity)
  have hH : 1 ≤ n + 1 := by omega
  have hlt : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < ε ^ 2 := by
    push_cast
    exact hn
  filter_upwards [(hR (n + 1) hH).eventually (gt_mem_nhds hlt), eventually_gt_atTop 0]
    with N h1 hN
  rw [dist_zero_right]
  have h := (key x k N hN hH).trans_lt h1
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h

end VdCDifference
