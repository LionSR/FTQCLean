/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.GaussianMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.BoxHierarchyNonAdj

/-!
# Causes of the Gaussian field for the boxes of the hierarchy

The Gaussian field of `GaussianMemory.lean` is a sum of fields of the scales `128^i`. A large
value of the field of scale `i` at a location is a *cause* (`ScaleWeights.causes`). For the boxes
of side `R^k`, `R = 128^20`, of `BoxHierarchy.lean`, the causes of the scales
`i ∈ (20 (k - 1), 20 k]` (the *band* of `k`) at the locations near a box of level `k` declare the
box (`docs/research/baths/quantum_dephasing_bath.md`, route B, "the probabilistic part").

* `boxCause K R θ k b`: a cause of a scale in the band of `k` at a location within `R^k` of the box
  `b` of level `k`.
* `boxVars k b`: the variables within `2 R^k` of the box. `eventOn_boxCause`: the event depends on
  these only. `boxVars_subset`: they grow with the level. `disjoint_boxVars`: **boxes that are not
  adjacent have disjoint variables.**
* `prob_boxCause_le`, `prob_boxCause_succ_le`, `prob_boxCause_zero_le`: the probability of a cause
  of a box, `≤ 2^308 exp(-A β^(20 k + 1))` at the level `k + 1`.
* `exists_cause_of_abs`: **a large value of the field has a cause** (as `exists_cause`, for
  `|φ| > η` instead of a fault).
* `mem_boxCause_of_mem_causes`: a cause of a scale in the band of `k` at `l` declares the box of
  level `k` of `l`.
-/

open Finset MeasureTheory

namespace LocalDecoder.Sweep

/-- The band of scales of the causes of the boxes of level `k`: `{0}` for `k = 0`, and
`(20 (k - 1), 20 k]` otherwise. -/
def band : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => Ioc (20 * k) (20 * (k + 1))

theorem le_of_mem_band {k i : ℕ} (h : i ∈ band k) : i ≤ 20 * k := by
  cases k with
  | zero => simpa [band] using h
  | succ k => exact (mem_Ioc.1 h).2

/-- Every scale lies in a band. -/
theorem exists_mem_band (i : ℕ) : ∃ k, i ∈ band k := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨0, by simp [band]⟩
  · refine ⟨(i - 1) / 20 + 1, mem_Ioc.2 ⟨?_, ?_⟩⟩ <;>
      have := Nat.div_add_mod (i - 1) 20 <;> have := Nat.mod_lt (i - 1) (by norm_num : 20 > 0) <;>
      omega

/-- A box has at most `r³` children. -/
theorem card_kidsOfR_le (r : ℕ) (b : ℕ × ℕ × ℕ) : #(kidsOfR r b) ≤ r ^ 3 := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, card_product, card_range]
  ring

/-- A box has at most `R³` children. -/
theorem card_kidsOf_le (b : ℕ × ℕ × ℕ) : #(kidsOf b) ≤ boxRatio ^ 3 := by
  unfold kidsOf
  exact card_kidsOfR_le _ b

namespace Circuit

open Torus Memory
open Toric.Extraction (Slot)

theorem causeRange_le (i : ℕ) : causeRange i ≤ 128 ^ i := by
  cases i with
  | zero => simp [causeRange]
  | succ i => rw [causeRange, pow_succ]; omega

variable {L T J : ℕ} [NeZero L] (K : ScaleWeights L T J)

/-- The variables within `2 R^k` of the box `b` of level `k`. -/
def boxVars (k : ℕ) (b : ℕ × ℕ × ℕ) : Set (Var L T J) :=
  {ξ | ∃ p : Pt₂ L, boxUp^[k] (boxOf p) = b ∧ Nr₂ (2 * boxRatio ^ k) p (varPos ξ)}

namespace ScaleWeights

/-- **The causes of a box**: a cause of a scale in the band of `k` at a location within `R^k` of
the box `b` of level `k`. -/
def boxCause (R θ : ℝ) (k : ℕ) (b : ℕ × ℕ × ℕ) : Set (Var L T J → ℝ) :=
  ⋃ l : Fin T × Slot L, ⋃ i ∈ band k,
    ⋃ (_ : ∃ p : Pt₂ L, boxUp^[k] (boxOf p) = b ∧ Nr₂ (boxRatio ^ k) p (placeOf l)),
      K.causes 0 R θ i l

theorem measurableSet_boxCause (R θ : ℝ) (k : ℕ) (b : ℕ × ℕ × ℕ) :
    MeasurableSet (K.boxCause R θ k b) :=
  MeasurableSet.iUnion fun l => (band k).measurableSet_biUnion fun i _ =>
    MeasurableSet.iUnion fun _ => K.measurableSet_causes 0 R θ i l

/-- The causes of a box depend only on the variables of the box. -/
theorem eventOn_boxCause (R θ : ℝ) (k : ℕ) (b : ℕ × ℕ × ℕ) :
    EventOn (boxVars k b) (K.boxCause R θ k b) := by
  intro x y hxy
  simp only [boxCause, Set.mem_iUnion]
  refine exists_congr fun l => exists_congr fun i => exists_congr fun hi =>
    exists_congr fun hp => ?_
  obtain ⟨p, hpb, hpl⟩ := hp
  refine K.eventOn_causes 0 R θ i l x y fun ξ hξ => hxy ξ ⟨p, hpb, (hpl.trans hξ).mono ?_⟩
  have h1 := (causeRange_le i).trans (Nat.pow_le_pow_right (by norm_num) (le_of_mem_band hi))
  have h2 : 128 ^ (20 * k) = boxRatio ^ k := by rw [pow_mul]
  rw [h2] at h1
  generalize boxRatio ^ k = r at *
  omega

/-- The variables of a child lie in the variables of its parent. -/
theorem boxVars_subset {k : ℕ} {b c : ℕ × ℕ × ℕ} (hc : c ∈ kidsOf b) :
    boxVars (L := L) (T := T) (J := J) k c ⊆ boxVars (k + 1) b := by
  rintro ξ ⟨p, hp, h⟩
  have h1 : boxUp^[k + 1] (boxOf p) = b :=
    (Function.iterate_succ_apply' boxUp k (boxOf p)).trans
      ((congrArg boxUp hp).trans (mem_kidsOf.1 hc))
  have h2 : 2 * boxRatio ^ k ≤ 2 * boxRatio ^ (k + 1) := by
    have h0 : 0 < boxRatio := by positivity
    generalize boxRatio = r at *
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right h0 k.le_succ)
  exact ⟨p, h1, h.mono h2⟩

/-- **Boxes that are not adjacent have disjoint variables.** -/
theorem disjoint_boxVars {k : ℕ} {c c' : ℕ × ℕ × ℕ} (h : ¬ boxAdj (L := L) k c c') :
    Disjoint (boxVars (L := L) (T := T) (J := J) k c) (boxVars k c') := by
  refine Set.disjoint_left.2 fun ξ ⟨p, hp, h1⟩ ⟨p', hp', h2⟩ => h ⟨p, p', hp, hp', ?_⟩
  exact (h1.trans h2.symm).mono (by omega)

/-- **The probability of a cause of a box**: at most the number of locations near the box times
the sum of the bounds of `prob_causes_le` over the band. -/
theorem prob_boxCause_le {A β R θ : ℝ} (hβ : 1 < β) (hθ0 : 0 < θ) (hθβ : β * θ ^ 2 ≤ 1)
    (hR0 : 0 ≤ R) (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (k : ℕ) (b : ℕ × ℕ × ℕ) :
    (fieldLaw L T J).real (K.boxCause R θ k b) ≤ 256 * (4 * boxRatio ^ k + 1) ^ 3 *
      ∑ i ∈ band k, (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) := by
  classical
  set G := univ.filter fun l : Fin T × Slot L =>
    ∃ p : Pt₂ L, boxUp^[k] (boxOf p) = b ∧ Nr₂ (boxRatio ^ k) p (placeOf l)
  have hsub : K.boxCause R θ k b ⊆ ⋃ l ∈ G, ⋃ i ∈ band k, K.causes 0 R θ i l := by
    intro x hx
    simp only [boxCause, Set.mem_iUnion] at hx
    obtain ⟨l, i, hi, hp, hx⟩ := hx
    exact Set.mem_biUnion (mem_filter.2 ⟨mem_univ _, hp⟩) (Set.mem_biUnion hi hx)
  have hG : (#G : ℝ) ≤ 256 * (4 * boxRatio ^ k + 1) ^ 3 := by
    rcases G.eq_empty_or_nonempty with h | ⟨l₀, h₀⟩
    · rw [h, card_empty, Nat.cast_zero]; positivity
    obtain ⟨p₀, hp₀, -⟩ := (mem_filter.1 h₀).2
    have h1 : G ⊆ univ.filter fun l : Fin T × Slot L =>
        Nr₂ (2 * boxRatio ^ k) p₀ (placeOf l) := fun l hl => by
      obtain ⟨p, hp, hpl⟩ := (mem_filter.1 hl).2
      refine mem_filter.2 ⟨mem_univ _, ((nr₂_of_iterate_eq k (hp₀.trans hp.symm)).trans
        hpl).mono (by omega)⟩
    have h2 := (card_le_card h1).trans (card_near_loc_le p₀ (2 * boxRatio ^ k))
    have h3 : 2 * (2 * boxRatio ^ k) + 1 = 4 * boxRatio ^ k + 1 := by ring
    rw [h3] at h2
    exact_mod_cast h2
  have hterm : ∀ i, 0 ≤ (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) := fun i => by
    positivity
  calc (fieldLaw L T J).real (K.boxCause R θ k b)
      ≤ (fieldLaw L T J).real (⋃ l ∈ G, ⋃ i ∈ band k, K.causes 0 R θ i l) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ l ∈ G, (fieldLaw L T J).real (⋃ i ∈ band k, K.causes 0 R θ i l) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ G, ∑ i ∈ band k, (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) :=
        sum_le_sum fun l _ => (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ =>
          K.prob_causes_le hβ le_rfl (by positivity) hθ0 hθβ hR0 hR i l)
    _ = #G * ∑ i ∈ band k, (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (sum_nonneg fun i _ => hterm i)

/-- The probability of a cause of a box of level `0`: at most `exp(-A)`. -/
theorem prob_boxCause_zero_le {A β R θ : ℝ} (hβ : 1 < β) (hθ0 : 0 < θ) (hθβ : β * θ ^ 2 ≤ 1)
    (hR0 : 0 ≤ R) (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (b : ℕ × ℕ × ℕ) :
    (fieldLaw L T J).real (K.boxCause R θ 0 b) ≤ Real.exp (-A) := by
  refine (K.prob_boxCause_le hβ hθ0 hθβ hR0 hR 0 b).trans ?_
  have h1 : (256 : ℝ) * (4 * (boxRatio : ℝ) ^ 0 + 1) ^ 3 *
      ∑ i ∈ band 0, (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) =
      32000 * (2 : ℝ)⁻¹ ^ 90 * Real.exp (-A) := by
    simp only [band, sum_singleton, pow_zero, mul_zero, zero_add, mul_one]
    ring
  rw [h1]
  have : (32000 : ℝ) * (2 : ℝ)⁻¹ ^ 90 ≤ 1 := by norm_num
  have := Real.exp_pos (-A)
  nlinarith

/-- **The probability of a cause of a box of level `k + 1`**: at most
`2^308 exp(-A β^(20 k + 1))`. -/
theorem prob_boxCause_succ_le {A β R θ : ℝ} (hA : 0 ≤ A) (hβ : 1 < β) (hθ0 : 0 < θ)
    (hθβ : β * θ ^ 2 ≤ 1) (hR0 : 0 ≤ R) (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (k : ℕ)
    (b : ℕ × ℕ × ℕ) :
    (fieldLaw L T J).real (K.boxCause R θ (k + 1) b) ≤
      2 ^ 308 * Real.exp (-(A * β ^ (20 * k + 1))) := by
  refine (K.prob_boxCause_le hβ hθ0 hθβ hR0 hR (k + 1) b).trans ?_
  set E := Real.exp (-(A * β ^ (20 * k + 1)))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- every term of the band is at most the first
  have h1 : ∀ i ∈ band (k + 1), (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) ≤
      (2 : ℝ)⁻¹ ^ (840 * k + 132) * E := fun i hi => by
    have hi' := mem_Ioc.1 hi
    refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hβ.le (by omega)) hA))) (Real.exp_pos _).le (by positivity)
  have h2 : ∑ i ∈ band (k + 1), (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) ≤
      20 * ((2 : ℝ)⁻¹ ^ (840 * k + 132) * E) := by
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, band, Nat.card_Ioc]
    congr 1
    norm_num
    ring_nf
  -- the number of locations
  have hb : (boxRatio : ℝ) = 2 ^ 140 := by
    rw [boxRatio, Nat.cast_pow]; norm_num
  have h3 : (256 : ℝ) * (4 * (boxRatio : ℝ) ^ (k + 1) + 1) ^ 3 ≤
      256 * 125 * (2 : ℝ) ^ (420 * k + 420) := by
    rw [hb]
    have ht : (1 : ℝ) ≤ ((2 : ℝ) ^ 140) ^ (k + 1) := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have ht3 : (((2 : ℝ) ^ 140) ^ (k + 1)) ^ 3 = 2 ^ (420 * k + 420) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    calc (256 : ℝ) * (4 * ((2 : ℝ) ^ 140) ^ (k + 1) + 1) ^ 3
        ≤ 256 * (5 * ((2 : ℝ) ^ 140) ^ (k + 1)) ^ 3 := by gcongr; linarith
      _ = 256 * 125 * (((2 : ℝ) ^ 140) ^ (k + 1)) ^ 3 := by ring
      _ = _ := by rw [ht3]
  have h7 : (2 : ℝ) ^ (420 * k + 420) * (2 : ℝ)⁻¹ ^ (840 * k + 132) ≤ 2 ^ 288 := by
    have h8 : (2 : ℝ) ^ (420 * k + 420) * (2 : ℝ)⁻¹ ^ (840 * k + 132) =
        2 ^ 288 * (2 : ℝ)⁻¹ ^ (420 * k) := by
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add]
      congr 1
      ring
    rw [h8]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hP : 0 ≤ (2 : ℝ) ^ (420 * k + 420) := by positivity
  have hQ : 0 ≤ (2 : ℝ)⁻¹ ^ (840 * k + 132) := by positivity
  generalize (2 : ℝ) ^ (420 * k + 420) = P at h3 h7 hP
  generalize (2 : ℝ)⁻¹ ^ (840 * k + 132) = Q at h2 h7 hQ
  calc _ ≤ 256 * 125 * P * (20 * (Q * E)) :=
        mul_le_mul h3 h2 (sum_nonneg fun i _ => by positivity) (by positivity)
    _ = 640000 * (P * Q) * E := by ring
    _ ≤ 2 ^ 20 * 2 ^ 288 * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h7 (mul_nonneg hP hQ)
          (by norm_num)) hE
    _ = 2 ^ 308 * E := by rw [← pow_add]

/-- **A large value of the field has a cause.** If no field of a scale `i` is larger than
`R θ^(-i)`, then `|φ| ≤ lam₀ R / (1 - θ)`. -/
theorem exists_cause_of_abs {lam lam₀ δ θ q R η : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ))
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR : 0 ≤ R)
    (hη : lam₀ * R / (1 - θ) ≤ η) {x : Var L T J → ℝ} {l : Fin T × Slot L}
    (hl : η < |K.field lam δ l x|) : ∃ i, x ∈ K.causes q R θ i l := by
  by_contra hno
  push Not at hno
  have h1 : ∀ i : Fin J, |K.part i l x| ≤ R * (θ ^ (i : ℕ))⁻¹ := fun i =>
    not_lt.1 fun h => hno i (.inr ⟨i.isLt, h⟩)
  have h3 : |K.field lam δ l x| ≤ lam₀ * R / (1 - θ) := by
    calc |K.field lam δ l x| ≤ ∑ i : Fin J, |lam * ((128 : ℝ) ^ (-δ)) ^ (i : ℕ) * K.part i l x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin J, lam₀ * R * θ ^ (i : ℕ) := by
          refine sum_le_sum fun i _ => ?_
          have hθi : 0 < θ ^ (i : ℕ) := by positivity
          rw [← hθ, abs_mul, abs_of_nonneg (by positivity), ← pow_mul, mul_comm 2, pow_mul]
          calc lam * (θ ^ (i : ℕ)) ^ 2 * |K.part i l x|
              ≤ lam₀ * (θ ^ (i : ℕ)) ^ 2 * (R * (θ ^ (i : ℕ))⁻¹) :=
                mul_le_mul (by gcongr) (h1 i) (abs_nonneg _) (by
                  have := hlam.trans hlam₀; positivity)
            _ = _ := by field_simp
      _ = lam₀ * R * ∑ i ∈ Finset.range J, θ ^ i := by
          rw [← mul_sum, Fin.sum_univ_eq_sum_range fun i => θ ^ i]
      _ ≤ lam₀ * R * (1 - θ)⁻¹ := by
          have := hlam.trans hlam₀
          gcongr
          rw [← tsum_geometric_of_lt_one hθ0.le hθ1]
          exact (summable_geometric_of_lt_one hθ0.le hθ1).sum_le_tsum _ fun _ _ => by positivity
      _ = _ := by rw [div_eq_mul_inv]
  linarith

/-- A cause of a scale in the band of `k` at `l` is a cause of the box of level `k` of `l`. -/
theorem mem_boxCause_of_mem_causes {R θ : ℝ} {i k : ℕ} (hi : i ∈ band k) {l : Fin T × Slot L}
    {x : Var L T J → ℝ} (hx : x ∈ K.causes 0 R θ i l) :
    x ∈ K.boxCause R θ k (boxUp^[k] (boxOf (placeOf l))) := by
  simp only [boxCause, Set.mem_iUnion]
  exact ⟨l, i, hi, ⟨placeOf l, rfl, nr₂_refl _ _⟩, hx⟩

end ScaleWeights

end Circuit

end LocalDecoder.Sweep
