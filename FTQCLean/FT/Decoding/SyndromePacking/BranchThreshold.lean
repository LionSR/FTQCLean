/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.BranchNoise

/-!
# Sharp uniform exponential base for a protected bit

For row width `b+1` the factor `2 b √(p(1-p))` in
`SyndromePacking.minWeight_site` cannot be replaced by any smaller
exponential base below one, even allowing an arbitrary constant
prefactor and the best syndrome-only predictor. Strictly above one,
a fixed nonzero error floor persists at unbounded distance.

Compare Dumer, Kovalev and Pryadko, arXiv:1412.6172, Theorem 2, and
Richardson, Shokrollahi and Urbanke (2001), Theorem 5 and Example 11.
The lower bounds are explicit local stochastic distributions on finite
trees. They require neither a channel independence model nor an iterative
decoder. The number of coordinates may grow exponentially in the
distance of the observed bit.
-/

open Finset Matrix Filter

namespace SyndromePacking.BranchCode.Blocks

variable {b m k t : ℕ} {p r : ℝ}

/-- The branching times the Bhattacharyya factor of a binary symmetric channel. -/
noncomputable def base (b : ℕ) (p : ℝ) : ℝ := b * (2 * Real.sqrt (p * (1 - p)))

theorem gain_lower (b : ℕ) (hm : 4 ≤ m) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    base b p ^ (2 * m) ≤ m * gain b m p := by
  have hc : (4 : ℝ) ^ m ≤ m * (m.centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom m hm).le
  have h : 0 ≤ p * (1 - p) := mul_nonneg hp (sub_nonneg.mpr hp')
  calc
    _ = (b : ℝ) ^ (2 * m) * ((4 : ℝ) ^ m * (p * (1 - p)) ^ m) := by
      rw [base, mul_pow, pow_mul (2 * Real.sqrt _), mul_pow, Real.sq_sqrt h, mul_pow]
      norm_num
    _ ≤ (b : ℝ) ^ (2 * m) * (m * (m.centralBinom : ℝ) * (p * (1 - p)) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (pow_nonneg h _)) (by positivity)
    _ = _ := by unfold gain mass; ring

/-- Every base strictly below `base b p` is overtaken by a finite block. -/
theorem exists_block (hp : 0 < p) (hp' : p < 1) (hr : 0 ≤ r) (hlt : r < base b p) :
    ∃ m : ℕ, 4 ≤ m ∧ r ^ (2 * m) < gain b m p := by
  obtain ⟨s, hs, hs'⟩ := exists_between hlt
  have hs0 : 0 < s := hr.trans_lt hs
  have hz : 1 < (base b p / s) ^ 2 :=
    one_lt_pow₀ ((one_lt_div hs0).mpr hs') (by decide)
  obtain ⟨m, hm, h⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hz).eventually_lt_const
      (show (0 : ℝ) < 1 from zero_lt_one))).exists
  rw [pow_one, div_lt_one (by positivity), ← pow_mul, div_pow, lt_div_iff₀ (by positivity)] at h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨m, hm, ?_⟩
  have hi : s ^ (2 * m) < gain b m p :=
    lt_of_mul_lt_mul_left (h.trans_le (gain_lower _ hm hp.le hp'.le)) hm'.le
  exact (pow_le_pow_left₀ hr hs.le _).trans_lt hi

theorem share_full (b m k : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    share b m k k p = mass m p * min 1 (gain b m p) ^ k := by
  have hm := mass_nonneg m hp hp'
  have ha : 0 ≤ gain b m p := by unfold gain; positivity
  rw [share, Nat.sub_self, pow_zero, mul_one]
  rcases le_total 1 (gain b m p) with h | h
  · rw [min_eq_left h, one_pow, min_eq_left (one_le_pow₀ h)]
  · rw [min_eq_right h, min_eq_right (pow_le_one₀ ha h)]

/-- No constant prefactor can compensate for using a smaller base. -/
theorem share_beats (hp : 0 < p) (hp' : p < 1) (hr : 0 ≤ r) (hr' : r < 1)
    (hlt : r < base b p) (C : ℝ) (N : ℕ) :
    ∃ m k : ℕ, 0 < m ∧ N < k ∧ C * r ^ (k * (2 * m)) < share b m k k p / 2 := by
  obtain ⟨m, hm, h⟩ := exists_block hp hp' hr hlt
  have hm' : 0 < m := by omega
  have hx : r ^ (2 * m) < min 1 (gain b m p) :=
    lt_min (pow_lt_one₀ hr hr' (by omega)) h
  have hpos : 0 < min 1 (gain b m p) := (pow_nonneg hr _).trans_lt hx
  have hsmall := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (pow_nonneg hr _) hpos.le)
    ((div_lt_one hpos).mpr hx)
  have hm0 := mass_pos m hp hp'
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop N).and ((hsmall.const_mul C).eventually_lt_const
    (show C * 0 < mass m p / 2 by rw [mul_zero]; positivity))).exists
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hpos _)] at hk'
  refine ⟨m, k, hm', hk, ?_⟩
  rw [Nat.mul_comm k, pow_mul, share_full _ _ _ hp.le hp'.le, mul_div_right_comm]
  exact hk'

/-- Error of a binary decision made from the syndrome. -/
noncomputable def risk {V X : Type*} [Fintype V] [DecidableEq V] (H : Matrix X V F2)
    (i : V) (ρ : Finset V → ℝ) (δ : (X → F2) → F2) : ℝ :=
  ∑ F with δ (H *ᵥ F2.indicator F) ≠ F2.indicator F i, ρ F

/-- A uniform distance exponent. The predictor may depend on the
entire fault distribution. The estimate need only be true beyond some
fixed distance and can use an arbitrary prefactor. -/
def SiteBound (b c : ℕ) (p r : ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    (H : Matrix X V F2), H.RowWeightLe (b + 1) → H.ColWeightLe c → ∀ (i : V) (d : ℕ), N ≤ d →
      (∀ D, fiber H 0 D → i ∈ D → d ≤ #D) → ∀ ρ, IsLocalStochastic ρ (fun _ => p) →
        ∃ δ, risk H i ρ δ ≤ C * r ^ d

variable {c : ℕ}

/-- The upper bound uses a single predictor for all admissible laws.
The column weight can be arbitrary. -/
theorem site_upper {V X : Type*} [Fintype V] [DecidableEq V] [Finite X]
    (G : Matrix X V F2) (i : V) {d : ℕ} (hG : G.RowWeightLe (b + 1)) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hs : base b p ≤ 1)
    (hd : ∀ D, fiber G 0 D → i ∈ D → d ≤ #D) :
    ∃ δ, ∀ ρ, IsLocalStochastic ρ (fun _ => p) → risk G i ρ δ ≤ base b p ^ d / b := by
  let _ := Fintype.ofFinite X
  let P : DistProblem X Unit V := ⟨G, 0⟩
  let δ := fun s => P.minWeightDecoder.decode s i
  refine ⟨δ, fun ρ hρ => ?_⟩
  have he (F) : δ (G *ᵥ F2.indicator F) ≠ F2.indicator F i ↔
      i ∈ residual P.minWeightDecoder F := by
    rw [residual, F2.mem_support, Decoder.residualOfSet, Pi.add_apply, add_comm]
    simp only [ne_eq, add_eq_zero_iff_eq_neg, F2.neg_eq]
    rfl
  unfold risk
  simp_rw [he]
  exact minWeight_site P.isMinWeight_minWeightDecoder hρ hG hb hp hp' hs i hd

theorem siteBound_of_le (c : ℕ) (hb : 0 < b) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) (hr : min 1 (base b p) ≤ r) : SiteBound b c p r := by
  refine ⟨1, 0, ?_⟩
  intro V X _ _ _ G hG _ i d _ hd ρ hρ
  rw [one_mul]
  by_cases h : 1 ≤ r
  · refine ⟨fun _ => 0, ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun F _ _ => hρ.nonneg F)).trans (hρ.sum_eq_one.le.trans (one_le_pow₀ h))
  have hle : base b p ≤ r := (min_le_iff.mp hr).resolve_left h
  obtain ⟨δ, hδ⟩ := site_upper G i hG hb hp hp' (hle.trans (le_of_not_ge h)) hd
  refine ⟨δ, (hδ ρ hρ).trans ?_⟩
  have hn : 0 ≤ base b p := by unfold base; positivity
  exact (div_le_self (pow_nonneg hn _) (by exact_mod_cast hb)).trans
    (pow_le_pow_left₀ hn hle d)

/-- **Exact minimax exponential base** for protection of one bit by a
binary parity-check system under local stochastic faults. The finite
threshold and exponent are uniform in the number of coordinates.
The converse already holds with at most two checks per coordinate. -/
theorem siteBound_iff (hb : 0 < b) (hc : 2 ≤ c) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : 0 ≤ r) :
    SiteBound b c p r ↔ min 1 (base b p) ≤ r := by
  refine ⟨?_, siteBound_of_le c hb hp hp'⟩
  rintro ⟨C, N, he⟩
  by_contra! h
  have hr' := h.trans_le (min_le_left _ _)
  have hl := h.trans_le (min_le_right _ _)
  have hp0 : 0 < p := hp.lt_of_ne fun hz => by
    rw [← hz] at hl
    exact hr.not_gt (by simpa [base] using hl)
  have hp1 : p < 1 := by linarith
  obtain ⟨m, k, hm, hk, hm'⟩ := share_beats hp0 hp1 hr hr' hl C N
  have hk0 : 0 < k := by omega
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (k * (2 * m)) := ⟨by positivity⟩
  have hn : N ≤ k * (2 * m) := hk.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨δ, hδ⟩ := he (H b (k * (2 * m)) (k * (2 * m))) row_width
    (column_width.mono hc) (root b _ _) _ hn (fun _ => root_distance)
    (noise b m k k p) (noise_ls m le_rfl hp hp1.le)
  exact hm'.not_ge ((miss le_rfl hp hp1.le δ).trans hδ)

/-- A constant fraction of unbranched levels is affordable strictly
above the transition. -/
theorem exists_shape (hp : 0 < p) (hp' : p < 1) (h : 1 < base b p) :
    ∃ m s : ℕ, 0 < m ∧ 0 < s ∧ 1 ≤ gain b m p ^ s * mass m p := by
  obtain ⟨m, hm, he⟩ := exists_block hp hp' zero_le_one h
  rw [one_pow] at he
  have hpos := mass_pos m hp hp'
  obtain ⟨s, hs, hs'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt he).eventually_gt_atTop (1 / mass m p))).exists
  exact ⟨m, s, by omega, hs, ((div_lt_iff₀ hpos).mp hs').le⟩

theorem constant_share {s : ℕ} (h : 1 ≤ gain b m p ^ s * mass m p) (D : ℕ) :
    share b m (s * D + D) (s * D) p = mass m p := by
  rw [share, Nat.add_sub_cancel_left, pow_mul, ← mul_pow, min_eq_left (one_le_pow₀ h), mul_one]

variable [NeZero b]

/-- **Positive error floor with growing kernel distance.** On these
trees the root distance is `(s+1)D(2m)` and every nonzero kernel word
has weight at least `D(2m)`. The same fault law confuses all predictors. -/
theorem error_floor {s D : ℕ} [NeZero ((s * D + D) * (2 * m))]
    (hp : 0 < p) (hp' : p < 1) (h : 1 ≤ gain b m p ^ s * mass m p)
    (δ : (Node b ((s * D + D) * (2 * m)) (s * D * (2 * m)) → F2) → F2) :
    mass m p / 2 ≤ risk (H b _ _) (root b _ _) (noise b m (s * D + D) (s * D) p) δ := by
  rw [← constant_share h D]
  exact miss (Nat.le_add_right _ _) hp.le hp'.le δ

end SyndromePacking.BranchCode.Blocks
