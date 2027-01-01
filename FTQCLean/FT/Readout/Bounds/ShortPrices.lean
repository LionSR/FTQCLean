/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.ShortDeadline
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Optimal short-deadline prices

The gate price and the control price have exact leading constants.
The free minima below range over physical lengths. We also give
the limit of the true gate minimum with prescribed lengths and
widths in the sufficient range.
-/

open Filter Topology

noncomputable section

namespace PauliReadout

/-- Least control width over all lengths and gate counts. -/
def freeWidth (k T : ℕ) := sInf {A | ∃ n G, Direct n k A G T}

/-- Least two-qubit gate excess over `n+2k`, optimizing over
physical lengths and available controls. -/
def freeExcess (k T : ℕ) := sInf {e | ∃ n A, Direct n k A (n + 2 * k + e) T}

/-- Additive error `k/(qT)` in a price `c k/T`, without rounding. -/
def Within (c q k T x : ℕ) : Prop :=
  c * q * k ≤ q * x * T + k ∧ q * x * T ≤ (c * q + 1) * k

/-- Both prices are necessary, and a single plan comes within
the claimed error of both targets at the same time. -/
theorem short_prices {k T q : ℕ} (hq : 1 ≤ q) (ht : Shared.threshold q ≤ T)
    (hk : (60 * q * T) ^ 2 ≤ k) :
    Within 3 q k T (freeWidth k T) ∧ Within 12 q k T (freeExcess k T) ∧
      ∃ R A e, Direct (k + R) k A (k + R + 2 * k + e) T ∧ q * R * T ≤ k ∧
        Within 3 q k T A ∧ Within 12 q k T e := by
  obtain ⟨R, C, e, hm, hr, ha, he⟩ := Shared.near hq ht hk
  have hd := hm (k + R) (R + C) le_rfl (by omega)
  have hw : R + C ∈ {A | ∃ n G, Direct n k A G T} := ⟨_, _, hd⟩
  have hg : e ∈ {p | ∃ n A, Direct n k A (n + 2 * k + p) T} := ⟨_, _, hd⟩
  have hw' : freeWidth k T ≤ R + C := Nat.sInf_le hw
  have hg' : freeExcess k T ≤ e := Nat.sInf_le hg
  have hl : 3 * q * k ≤ q * freeWidth k T * T + k := by
    obtain ⟨n, G, hp⟩ : ∃ n G, Direct n k (freeWidth k T) G T := Nat.sInf_mem ⟨_, hw⟩
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < T + 3)
    linarith [Nat.mul_le_mul_right k (show 9 * q ≤ T by have := Shared.threshold_le ht; omega),
      Nat.mul_le_mul_left (q * T) hp.short_lower.1]
  have hu : 12 * q * k ≤ q * freeExcess k T * T + k := by
    obtain ⟨n, A, hp⟩ : ∃ n A, Direct n k A (n + 2 * k + freeExcess k T) T :=
      Nat.sInf_mem ⟨_, hg⟩
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < T + 30)
    linarith [Nat.mul_le_mul_right k (Shared.threshold_le ht),
      Nat.mul_le_mul_left (q * T) hp.copy_charge]
  refine ⟨⟨hl, le_trans ?_ ha⟩, ⟨hu, le_trans ?_ he⟩,
    R, R + C, e, hd, hr, ⟨hl.trans ?_, ha⟩, hu.trans ?_, he⟩ <;> gcongr

/-- The deadline grows, but stays small compared with the
square root of the payload. -/
structure ShortRegime {α : Type*} (l : Filter α) (k T : α → ℕ) : Prop where
  positive : ∀ᶠ i in l, 0 < k i
  large : Tendsto T l atTop
  small : Tendsto (fun i => (T i : ℝ) ^ 2 / k i) l (𝓝 0)

namespace ShortRegime

variable {α : Type*} {l : Filter α} {k T n A : α → ℕ} {c q : ℕ}

theorem budgets (h : ShortRegime l k T) (_hq : 1 ≤ q) :
    ∀ᶠ i in l, Shared.threshold q ≤ T i ∧ (60 * q * T i) ^ 2 ≤ k i := by
  have hh := h.small.const_mul ((60 * (q : ℝ)) ^ 2)
  rw [mul_zero] at hh
  filter_upwards [h.large.eventually (eventually_ge_atTop (Shared.threshold q)), h.positive,
    hh.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hi hk ht
  refine ⟨hi, ?_⟩
  change (60 * (q : ℝ)) ^ 2 * ((T i : ℝ) ^ 2 / k i) < 1 at ht
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, ← mul_pow] at ht
  exact_mod_cast ht.le

private theorem limit {x : α → ℕ} (h : ShortRegime l k T)
    (hu : ∀ q : ℕ, 1 ≤ q → ∀ᶠ i in l, Within c q (k i) (T i) (x i)) :
    Tendsto (fun i => (x i : ℝ) * T i / k i) l (𝓝 (c : ℝ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hu (m + 1) (by omega), h.positive] with i hi hk
  have hp : 0 < (k i : ℝ) := by positivity
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) hm
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    field_simp
    have he : (c : ℝ) * (m + 1) * k i ≤ (m + 1 : ℝ) * x i * T i + k i := by
      exact_mod_cast hi.1
    linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  field_simp
  have he : ((m : ℝ) + 1) * x i * T i ≤ (c * (m + 1 : ℝ) + 1) * k i := by
    exact_mod_cast hi.2
  linarith

/-- **Exact leading constants with no prescribed physical length.** -/
theorem prices (h : ShortRegime l k T) :
    Tendsto (fun i => (freeWidth (k i) (T i) : ℝ) * T i / k i) l (𝓝 3) ∧
    Tendsto (fun i => (freeExcess (k i) (T i) : ℝ) * T i / k i) l (𝓝 12) := by
  constructor
  · simpa only [Nat.cast_ofNat] using limit (c := 3) (x := fun i => freeWidth (k i) (T i)) h
      fun q hq => (h.budgets hq).mono fun _ hi =>
        (short_prices hq hi.1 hi.2).1
  simpa only [Nat.cast_ofNat] using limit (c := 12) (x := fun i => freeExcess (k i) (T i)) h
    fun q hq => (h.budgets hq).mono fun _ hi =>
    (short_prices hq hi.1 hi.2).2.1

/-- Prescribed lengths and widths. A positive margin over `3k/T`
copy wires and a positive multiple of `k/T` spare sites suffice.
Both margins may be arbitrarily small. -/
theorem fixed_price (h : ShortRegime l k T) (hq : 1 ≤ q)
    (hw : ∀ᶠ i in l, k i ≤ n i ∧ k i ≤ q * (n i - k i) * T i ∧
      (3 * q + 1) * k i + q * (n i - k i) * T i ≤ q * A i * T i) :
    (∀ᶠ i in l, Direct (n i) (k i) (A i) (deadlineGates (n i) (k i) (A i) (T i)) (T i)) ∧
    Tendsto (fun i => ((deadlineGates (n i) (k i) (A i) (T i) - (n i + 2 * k i) : ℕ) : ℝ)
      * T i / k i) l (𝓝 12) := by
  let g i := deadlineGates (n i) (k i) (A i) (T i)
  have hu (m : ℕ) (hm : q ≤ m) : ∀ᶠ i in l,
      Direct (n i) (k i) (A i) (g i) (T i) ∧
      Within 12 m (k i) (T i) (g i - (n i + 2 * k i)) := by
    filter_upwards [h.budgets (hq.trans hm), hw, h.large.eventually (eventually_gt_atTop 0)]
      with i ⟨ht, hk⟩ ⟨hn, hr, ha⟩ hp
    obtain ⟨R, C, hR, hC, hs⟩ := Shared.minimum (hq.trans hm) ht hk
    have h₁ : k i + R ≤ n i := by
      have hl : R ≤ n i - k i := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < q * T i by positivity)
        linarith [Nat.mul_le_mul_right (R * T i) hm]
      omega
    have h₂ : n i - k i + C ≤ A i := by
      have hm' : 0 < m := hq.trans hm
      apply Nat.le_of_mul_le_mul_left _ (show 0 < q * m * T i by positivity)
      linarith [Nat.mul_le_mul_left q hC, Nat.mul_le_mul_left m ha,
        Nat.mul_le_mul_right (k i) hm, Nat.zero_le (q * m * R * T i)]
    obtain ⟨e, he, hd, hl, hu⟩ := hs _ _ h₁ h₂
    change g i = _ at he
    rw [he, Nat.add_sub_cancel_left]
    exact ⟨hd, hl, hu⟩
  refine ⟨(hu q le_rfl).mono fun _ hi => hi.1, ?_⟩
  suffices hh : ∀ m : ℕ, 1 ≤ m →
      ∀ᶠ i in l, Within 12 m (k i) (T i) (g i - (n i + 2 * k i)) by
    simpa only [Nat.cast_ofNat] using limit h hh
  intro m _
  filter_upwards [hu (q + m) (by omega)] with i hi
  obtain ⟨hl, hh⟩ := hi.2
  let e := g i - (n i + 2 * k i)
  change Within 12 m (k i) (T i) e
  change 12 * (q + m) * k i ≤ (q + m) * e * T i + k i at hl
  change (q + m) * e * T i ≤ _ at hh
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (show 0 < q + m by omega)
  · linarith [Nat.mul_le_mul_left m hl, Nat.zero_le (q * k i)]
  linarith [Nat.mul_le_mul_left m hh, Nat.zero_le (q * k i)]

end ShortRegime

end PauliReadout
