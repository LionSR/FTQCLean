/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ReportRadius

/-!
# Sharp leading communication cost for sparse reports

Let `y ≥ nq` satisfy `y log(y/(nq)) − y + nq = k log 2`. Throughout the
regime `y → ∞`, `y/n → 0`, the least fixed word length with probability of
error at most `2⁻ᵏ` for *all* local-stochastic report laws is asymptotic
to `y log₂(n/y)`. The cap code attains the same limit. No relation between
the mean and the requested precision is needed.
-/

open Real Filter Topology IsLocalStochastic IsLocalStochastic.Count

namespace SparseReports

noncomputable section

variable {n b k : ℕ} {q y : ℝ}

private theorem log_two : 0 < log 2 := log_pos (by norm_num)

/-- Finite bounds, separating the leading position cost from the overhead. -/
theorem size_sandwich (hm : 0 < n * q) (hq : q ≤ 1) (hk : 1 ≤ k)
    (hy : y < n) (he : y = size n q k) :
    ((1 - y / n) * y - √(2 * y) - 2) * BinaryRate.bits (y / n) - 1 ≤ optimal n q k ∧
      optimal n q k ≤ bits n ⌈y⌉₊ ∧
      (bits n ⌈y⌉₊ : ℝ) ≤ (y + 1) * BinaryRate.bits (y / n) + y / log 2 + 1 := by
  have hp := hm.trans_le ((size_spec hm k).1.trans_eq he.symm)
  have hn := hp.trans hy
  have hx := (div_lt_one hn).mpr hy
  have hr : 0 ≤ BinaryRate.bits (y / n) := by
    rw [BinaryRate.bits,log_inv]
    exact div_nonneg (neg_nonneg.mpr (log_nonpos (by positivity) hx.le)) log_two.le
  refine ⟨?_,by rw [he]; exact (feasible_size hm k).min,?_⟩
  · obtain ⟨C,hc⟩ := optimal_works n q k
    let a := (1 - y / n) * y - √(2 * y) - 1
    have hf : (1 - y / n) * y - √(2 * y) - 2 ≤ (⌊a⌋₊ : ℝ) := by
      have h := Nat.lt_floor_add_one a
      unfold a at *
      linarith only [h]
    rw [sub_le_iff_le_add]
    refine le_trans (mul_le_mul_of_nonneg_right hf hr) ?_
    by_cases ht : 1 ≤ ⌊a⌋₊
    · have hl := Nat.floor_le (show 0 ≤ a from zero_le_one.trans (Nat.floor_pos.mp ht))
      have hh := hc.size_lower (by simpa using hm) hq hk (by simpa using hy : y <
        Fintype.card (Fin n)) (by simpa using he) ht (by
          rw [Fintype.card_fin]
          unfold a at hl
          linarith only [hl])
      simpa using hh
    · rw [show ⌊a⌋₊ = 0 by omega,Nat.cast_zero,zero_mul]
      positivity
  · refine (bits_upper (div_pos hp hn) hx.le n ⌈y⌉₊).trans ?_
    rw [mul_div_cancel₀ _ hn.ne']
    exact add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hp.le).le hr) _) _

variable {ι : Type*} {l : Filter ι} {N K B : ι → ℕ} {Q Y : ι → ℝ}

private theorem upper_tends (hy : Tendsto Y l atTop) {R : ι → ℝ} (hr : Tendsto R l atTop) :
    Tendsto (fun i => ((Y i + 1) * R i + Y i / log 2 + 1) / (Y i * R i)) l (𝓝 1) := by
  have h : Tendsto (fun i => 1 + 1 / Y i + (log 2)⁻¹ / R i + 1 / (Y i * R i)) l (𝓝 1) := by
    simpa using (((hy.const_div_atTop 1).const_add 1).add
      (hr.const_div_atTop (log 2)⁻¹)).add ((hy.atTop_mul_atTop₀ hr).const_div_atTop 1)
  refine h.congr' ?_
  filter_upwards [hy.eventually (eventually_gt_atTop 0),hr.eventually (eventually_gt_atTop 0)]
    with i hi hj
  have := log_two
  field_simp

private theorem lower_tends (hy : Tendsto Y l atTop) {R : ι → ℝ} (hr : Tendsto R l atTop)
    (hd : Tendsto (fun i => Y i / N i) l (𝓝 0)) :
    Tendsto (fun i => (((1 - Y i / N i) * Y i - √(2 * Y i) - 2) * R i - 1) /
      (Y i * R i)) l (𝓝 1) := by
  have hs : Tendsto (fun i => √(2 * Y i) / Y i) l (𝓝 0) := by
    have h : Tendsto (fun i => √(2 / Y i)) l (𝓝 0) := by
      simpa using (hy.const_div_atTop 2).sqrt
    refine h.congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with i hi
    conv_rhs =>
      rhs
      rw [← Real.sqrt_sq hi.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have h : Tendsto (fun i => 1 - Y i / N i - √(2 * Y i) / Y i - 2 / Y i -
      1 / (Y i * R i)) l (𝓝 1) := by
    simpa using (((hd.const_sub 1).sub hs).sub (hy.const_div_atTop 2)).sub
      ((hy.atTop_mul_atTop₀ hr).const_div_atTop 1)
  refine h.congr' ?_
  filter_upwards [hy.eventually (eventually_gt_atTop 0),hr.eventually (eventually_gt_atTop 0)]
    with i hi hj
  field_simp

/-- Leading bit cost at a possibly nonintegral report count. -/
def cost (n : ℕ) (y : ℝ) := y * BinaryRate.bits (y / n)

private theorem cost_squeeze (hm : ∀ᶠ i in l, 0 < N i * Q i)
    (hq : ∀ᶠ i in l, Q i ≤ 1) (hk : ∀ᶠ i in l, 1 ≤ K i)
    (he : ∀ᶠ i in l, Y i = size (N i) (Q i) (K i))
    (hy : Tendsto Y l atTop) (hd : Tendsto (fun i => Y i / N i) l (𝓝 0))
    (hb : ∀ᶠ i in l, optimal (N i) (Q i) (K i) ≤ B i ∧ B i ≤ bits (N i) ⌈Y i⌉₊) :
    Tendsto (fun i => B i / cost (N i) (Y i)) l (𝓝 1) := by
  have hp : ∀ᶠ i in l, 0 < (N i : ℝ) := by
    filter_upwards [hm] with i hi
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (by intro h; rw [← h,zero_mul] at hi; exact hi.false)
  have h : Tendsto (fun i => Y i / N i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hd,?_⟩
    filter_upwards [hp,hy.eventually (eventually_gt_atTop 0)] with i hi hj
    exact div_pos hj hi
  have hr := BinaryRate.tendsto_bits h
  have hp' : ∀ᶠ i in l, 0 ≤ cost (N i) (Y i) := by
    filter_upwards [hy.eventually (eventually_ge_atTop 0),hr.eventually (eventually_ge_atTop 0)]
      with i hi hj
    exact mul_nonneg hi hj
  have hh : ∀ᶠ i in l, Y i < N i := by
    filter_upwards [hp,hd.eventually (gt_mem_nhds zero_lt_one)] with i hi hj
    exact (div_lt_one hi).mp hj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_tends hy hr hd)
    (upper_tends hy hr) ?_ ?_
  · filter_upwards [hm,hq,hk,he,hb,hp',hh] with i hi hj hl hu hv hw ht
    exact div_le_div_of_nonneg_right ((size_sandwich hi hj hl ht hu).1.trans
      (Nat.cast_le.mpr hv.1)) hw
  filter_upwards [hm,hq,hk,he,hb,hp',hh] with i hi hj hl hu hv hw ht
  exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr hv.2).trans
    (size_sandwich hi hj hl ht hu).2.2) hw

/-- **Uniform sharp scaling.** The minimum word length and the length
of the explicit cap prescription have the same leading term. -/
theorem optimal_and_cap (hm : ∀ᶠ i in l, 0 < N i * Q i)
    (hq : ∀ᶠ i in l, Q i ≤ 1) (hk : ∀ᶠ i in l, 1 ≤ K i)
    (he : ∀ᶠ i in l, Y i = size (N i) (Q i) (K i))
    (hy : Tendsto Y l atTop) (hd : Tendsto (fun i => Y i / N i) l (𝓝 0)) :
    Tendsto (fun i => optimal (N i) (Q i) (K i) / cost (N i) (Y i)) l (𝓝 1) ∧
      Tendsto (fun i => bits (N i) ⌈Y i⌉₊ / cost (N i) (Y i)) l (𝓝 1) := by
  have hb : ∀ᶠ i in l, optimal (N i) (Q i) (K i) ≤ bits (N i) ⌈Y i⌉₊ := by
    filter_upwards [hm,he] with i hi hj
    rw [hj]
    exact (feasible_size hi _).min
  exact ⟨cost_squeeze hm hq hk he hy hd (hb.mono fun _ h => ⟨le_rfl,h⟩),
    cost_squeeze hm hq hk he hy hd (hb.mono fun _ h => ⟨h,le_rfl⟩)⟩

end

end SparseReports
