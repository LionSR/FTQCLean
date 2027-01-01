/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Offset

/-!
# Optimal block scale at an additive distance from the rate limit

Put `L=log(1/p)`, `Z=log(m/ε)` and `A=log(3e)`. For every
fixed `a>2A` the shortest block with redundant fraction at most
`p(L+a)/log 2` has order `L² Z/p`. The two limiting constants
are bracketed by `2/(a-A)²` and `2/(a-2A)²`. There is also a
variable-margin result giving an asymptotic equivalent when the
additive allowance tends to infinity more slowly than `L`.
-/

open Filter Real Topology

noncomputable section

namespace StabCode.Memory.Active

variable {α : Type*} {l : Filter α} {P E C : α → ℝ} {N : α → ℕ} {η a b c : ℝ}
  {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)]

/-- An arbitrary family satisfying the indicated rate constraint. -/
theorem obstruction (h : Active l (fun i => Fintype.card (I i)) P E)
    (schedule : ∀ i, I i → D i) (hc : ∀ᶠ i in l, 0 < C i)
    (hs : Tendsto (fun i => C i / log (P i)⁻¹) l (𝓝 0))
    (hn : ∀ᶠ i in l, AtOffset (N i) (Tilt.offset + C i) (schedule i) (P i) (E i))
    (hη : 0 < η) (ha : a < 2) :
    ∀ᶠ i in l, a * log (P i)⁻¹ ^ 2 * log (Fintype.card (I i) / E i) ≤
      N i * P i * (C i + (1 + log 3 + η)) ^ 2 := by
  classical
  have hh (i : α) (hi : AtOffset (N i) (Tilt.offset + C i) (schedule i) (P i) (E i))
      (hp : 0 < P i ∧ P i ≤ 1)
      (he : 0 < E i ∧ E i < 1 ∧ E i < Fintype.card (I i) * P i) :=
    hi.layers hp.1 hp.2 he.1 he.2.1 he.2.2
  choose! K R hK using hh
  have ht := (hn.and (h.small.and h.budget)).mono fun i hi => hK i hi.1 hi.2.1 hi.2.2
  let F := fun i => C i + (1 + log 3 + η)
  have hf : ∀ᶠ i in l, η ≤ F i := by
    filter_upwards [hc] with i hi
    unfold F
    linarith [log_pos (by norm_num : (1 : ℝ) < 3)]
  have hf' : Tendsto (fun i => F i / log (P i)⁻¹) l (𝓝 0) := by
    simpa only [F, add_div, add_zero] using (hs.add (h.log_growth.const_div_atTop (1 + log 3 + η)))
  have hr : ∀ᶠ i in l, R i * log 2 ≤ (K i + (R i : ℝ)) * P i *
      (log (P i)⁻¹ + (1 + log 3 + F i - η)) := by
    filter_upwards [ht] with i hi
    rw [show 1 + log 3 + F i - η = Tilt.offset + C i by unfold F Tilt.offset; ring]
    exact hi.2.2
  have hu := Layers.probe_cost (ht.mono fun _ hi => hi.2.1) (tendsto_nhdsWithin_iff.mp
    h.noise).1 hη hf hf' hr ha
  filter_upwards [hu, ht, h.small] with i hi hj hp
  have hk : K i ≤ N i := by rw [← hj.1]; exact Nat.le_add_right _ _
  exact hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hp.1.le) (sq_nonneg _))

/-- **Variable additive allowance.** Every upper design from the
plan has a matching converse up to the displayed offset. -/
theorem window (h : Active l (fun i => Fintype.card (I i)) P E)
    (schedule : ∀ i, I i → D i) (hc : ∀ᶠ i in l, 0 < C i)
    (hs : Tendsto (fun i => C i / log (P i)⁻¹) l (𝓝 0))
    (hη : 0 < η) (ha : a < 2) (hb : 2 < b) :
    ∀ᶠ i in l, let m := Fintype.card (I i)
                let n := leastAtOffset (Tilt.offset + C i) (schedule i) (P i) (E i)
                let u := Tilt.plan m (P i) (Tilt.slack (C i) (P i)) (E i)
                AtOffset n (Tilt.offset + C i) (schedule i) (P i) (E i) ∧
                AtOffset u (Tilt.offset + C i) (schedule i) (P i) (E i) ∧ n ≤ u ∧
                a * log (P i)⁻¹ ^ 2 * log (m / E i) ≤
                  n * P i * (C i + (1 + log 3 + η)) ^ 2 ∧
                u * P i * (C i) ^ 2 ≤ b * log (P i)⁻¹ ^ 2 * log (m / E i) := by
  have hu : ∀ᶠ i in l, AtOffset
      (Tilt.plan (Fintype.card (I i)) (P i) (Tilt.slack (C i) (P i)) (E i))
      (Tilt.offset + C i) (schedule i) (P i) (E i) := by
    filter_upwards [h.small, h.budget, hc, h.valid hs] with i hp he hC hv
    exact Tilt.atOffset _ he.1 he.2.1 hC hp.1 hp.2 hv.1 hv.2
  have hn := hu.mono fun _ hi => (leastAtOffset_spec hi).1
  filter_upwards [hu, h.obstruction schedule hc hs hn hη ha, h.plan_cost hc hs hb]
    with i hi hl hr
  exact ⟨(leastAtOffset_spec hi).1, hi, (leastAtOffset_spec hi).2, hl, hr⟩

/-- **Critical scale for the minimum.** No hypothesis on the
relative rates of change of the stage count, noise and risk. -/
theorem critical (h : Active l (fun i => Fintype.card (I i)) P E)
    (schedule : ∀ i, I i → D i) (hc : 2 * (1 + log 3) < c)
    (ha : a < 2 / (c - (1 + log 3)) ^ 2)
    (hb : 2 / (c - 2 * (1 + log 3)) ^ 2 < b) :
    ∀ᶠ i in l, let n := leastAtOffset c (schedule i) (P i) (E i)
                let s := log (P i)⁻¹ ^ 2 * log (Fintype.card (I i) / E i)
                AtOffset n c (schedule i) (P i) (E i) ∧
                a * s ≤ n * P i ∧ n * P i ≤ b * s := by
  have hC := sub_pos.mpr hc
  have hC' : 0 < c - (1 + log 3) := by linarith [log_pos (by norm_num : (1 : ℝ) < 3)]
  rw [lt_div_iff₀ (by positivity)] at ha
  rw [div_lt_iff₀ (by positivity)] at hb
  have ht : Tendsto (fun η : ℝ => a * (c - (1 + log 3) + η) ^ 2) (𝓝[>] 0)
      (𝓝 (a * (c - (1 + log 3)) ^ 2)) := by
    simpa using ((((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0)).mono_right
      nhdsWithin_le_nhds).const_add (c - (1 + log 3))).pow 2).const_mul a
  obtain ⟨η, hη, ha'⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    (ht.eventually_lt_const ha)).exists
  have hw := h.window schedule (Eventually.of_forall (fun _ => hC))
    (h.log_growth.const_div_atTop _) hη ha' hb
  filter_upwards [hw, h.small] with i hi hp
  obtain ⟨hn, _, hnu, hl, hu⟩ := hi
  rw [show Tilt.offset + (c - 2 * (1 + log 3)) = c by unfold Tilt.offset; ring] at hn hnu hl
  rw [show c - 2 * (1 + log 3) + (1 + log 3 + η) = c - (1 + log 3) + η by ring] at hl
  refine ⟨hn, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos (add_pos hC' hη))
    linarith only [hl]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hC)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnu) hp.1.le) (sq_nonneg _)).trans ?_
  linarith only [hu]

/-- **Exact leading constant for a growing additive allowance.**
If `C → ∞` but `C=o(log(1/p))`, the *shortest* block with
`r/n ≤ p(log(1/p)+C)/log 2` is asymptotic to
`2 log(1/p)² log(m/ε)/(p C²)`. -/
theorem critical_limit (h : Active l (fun i => Fintype.card (I i)) P E)
    (schedule : ∀ i, I i → D i) (hc : Tendsto C l atTop)
    (hs : Tendsto (fun i => C i / log (P i)⁻¹) l (𝓝 0)) :
    Tendsto (fun i => leastAtOffset (C i) (schedule i) (P i) (E i) * P i * (C i) ^ 2 /
      (log (P i)⁻¹ ^ 2 * log (Fintype.card (I i) / E i))) l (𝓝 2) := by
  let F := fun i => C i - Tilt.offset
  let d := 1 + log 3 + 1
  have hf : ∀ᶠ i in l, 0 < F i := (hc.eventually (eventually_gt_atTop Tilt.offset)).mono
    fun i hi => sub_pos.mpr hi
  have ht : Tendsto (fun i => F i / log (P i)⁻¹) l (𝓝 0) := by
    simpa only [F, sub_div, sub_zero] using (hs.sub (h.log_growth.const_div_atTop Tilt.offset))
  have hr (a e : ℝ) : Tendsto (fun i => a * ((F i + e) / C i) ^ 2) l (𝓝 a) := by
    have hx := (((hc.const_div_atTop (e - Tilt.offset)).const_add 1).pow 2).const_mul a
    simp only [add_zero, one_pow, mul_one] at hx
    refine hx.congr' ?_
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with i hi
    unfold F
    field_simp
    ring
  have hC := hc.eventually (eventually_gt_atTop 0)
  have hz := h.risk_growth.eventually (eventually_gt_atTop 0)
  have hl := h.log_growth.eventually (eventually_gt_atTop 0)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', haa, ha'⟩ := exists_between ha
    have hw := h.window schedule hf ht zero_lt_one ha' (by norm_num : (2 : ℝ) < 3)
    filter_upwards [hw, hz, hl, hC, hf, (hr a d).eventually_lt_const haa]
      with i hi hZ hL hC₀ hF hh
    obtain ⟨_, _, _, hu, _⟩ := hi
    rw [show Tilt.offset + F i = C i by unfold F; ring] at hu
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hh
    have hd : 0 < F i + d := by unfold d; positivity
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hd).le
    change a' * _ * _ ≤ _ * (F i + d) ^ 2 at hu
    linarith only [mul_lt_mul_of_pos_right hh (show 0 < log (P i)⁻¹ ^ 2 *
      log (Fintype.card (I i) / E i) by positivity),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (C i))]
  obtain ⟨b', hbb, hb'⟩ := exists_between hb
  have hw := h.window schedule hf ht zero_lt_one (by norm_num : (1 : ℝ) < 2) hbb
  filter_upwards [hw, hz, hl, hC, hf, h.small, (hr b 0).eventually_const_lt hb']
    with i hi hZ hL hC₀ hF hp hh
  obtain ⟨_, _, hnu, _, hu⟩ := hi
  rw [show Tilt.offset + F i = C i by unfold F; ring] at hnu
  rw [add_zero, div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at hh
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (sq_pos_of_pos hF).le
  have hv := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnu) hp.1.le) (sq_nonneg _)).trans hu
  linarith only [mul_lt_mul_of_pos_right hh (show 0 < log (P i)⁻¹ ^ 2 *
    log (Fintype.card (I i) / E i) by positivity),
    mul_le_mul_of_nonneg_right hv (sq_nonneg (C i))]

end StabCode.Memory.Active
