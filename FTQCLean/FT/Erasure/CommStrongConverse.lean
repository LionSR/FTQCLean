/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.ProjectedLoss
import FTQCLean.FT.Erasure.StrongConverse

/-!
# Strong converses from local commutation recovery

Combining `GroupLoss.meanLogical_ge_comm` with the singleton loss-class floor on
the commutation code `commCode b g S` strictly improves the Delfosse–Zémor
erasure ceiling (arXiv:1205.7036, Theorem 3.8) for **every** check weight `w ≥ 2`
and **every** erasure rate `0 < p < 1/2`, with no distance, column-degree, or
`w p ≥ 1` hypothesis.

* At `t = 0` (untouched commutation rows alone), the ceiling
  `commCeiling p w = 1 - 2p / (1 - (1 - 2p)(1 - p)^(w-1) - p(1 - 2p)^(w-1))`
  is strictly below `delfosseZemor p w` for every `w ≥ 2` and `0 < p < 1/2`,
  and equals `0` at `w = 2`.
* Adding singleton loss-class nullity on `commCode` yields `commRateCeiling p w a t γ`,
  sharpening `w = 6, p = 1/5` from `0.5021` (Delfosse–Zémor) and `0.4951`
  (singleton loss classes alone) to `< 0.4834`, with exponential entanglement-fidelity
  decay `F_e ≤ exp(-n / 47000)` unconditionally (and `F_e ≤ exp(-n / 12000)` at
  distance `d ≥ 2`).
* At `w = 4, p = 1/10`, where singleton loss classes alone do not improve
  `delfosseZemor (1/10) 4 > 0.5201`, `commCeiling (1/10) 4 < 0.453` yields
  `F_e ≤ exp(-n / 11000)` unconditionally (and `exp(-n / 2710)` at `d ≥ 2`) for
  rate `≥ 1/2`, and combining local commutation recovery with singleton loss
  classes unlocks `t = 2` to push the rate ceiling below `0.4203` (nearly `10`
  percentage points below Delfosse–Zémor), giving `F_e ≤ exp(-n / 78000)` even
  at rate `9/20 = 0.45`.
-/

open Finset Module Submodule Real Capacity binomialExcess

namespace GroupLoss

/-! ### Rate ceilings from local commutation recovery -/

/-- Slope of the local-commutation erasure bound at `t = 0`. -/
noncomputable def commSlope (p : ℝ) (w : ℕ) : ℝ :=
  1 - (1 - 2 * p) * (1 - p) ^ (w - 1) - p * (1 - 2 * p) ^ (w - 1)

/-- Rate ceiling from local commutation recovery at `t = 0`. -/
noncomputable def commCeiling (p : ℝ) (w : ℕ) : ℝ :=
  1 - 2 * p / commSlope p w

/-- Slope combining local commutation recovery with singleton loss-class nullity
at trial count `t` and local rank cap `a`. -/
noncomputable def commRateSlope (p : ℝ) (w a t : ℕ) : ℝ :=
  let z := (1 - p) ^ (w - 1)
  1 - recoveryGain p w * ((1 - p) ^ w + p * slope t a z * w)

/-- Rate ceiling combining local commutation recovery with singleton loss-class nullity. -/
noncomputable def commRateCeiling (p : ℝ) (w a t : ℕ) (γ : ℝ) : ℝ :=
  let z := (1 - p) ^ (w - 1)
  1 - (2 * p - recoveryGain p w * p * (t * slope t a z - binomialExcess t a z) * γ) /
    commRateSlope p w a t

theorem recoveryGain_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (w : ℕ) :
    0 ≤ recoveryGain p w := by
  unfold recoveryGain
  set t := p / (1 - p)
  have ht0 : 0 ≤ t := div_nonneg hp (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hpow0 : 0 ≤ (1 - t) ^ (w - 1) := pow_nonneg (sub_nonneg.2 ht1) _
  have h1 : t * (1 - (1 - t) ^ (w - 1)) ≤ t :=
    mul_le_of_le_one_right ht0 (by linarith)
  linarith

/-- Exact simplification of `recoveryGain p w * (1 - p)^w`. -/
theorem recoveryGain_mul_pow_eq {p : ℝ} (hp : p < 1) {w : ℕ} (hw : 1 ≤ w) :
    recoveryGain p w * (1 - p) ^ w =
      (1 - 2 * p) * (1 - p) ^ (w - 1) + p * (1 - 2 * p) ^ (w - 1) := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hsplit : (1 - p) ^ w = (1 - p) * (1 - p) ^ (w - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hw]
  have hsub : 1 - p / (1 - p) = (1 - 2 * p) / (1 - p) := by
    field_simp [hq]
    ring
  dsimp only [recoveryGain]
  rw [hsub, hsplit, div_pow]
  have hpow : (1 - p) ^ (w - 1) ≠ 0 := pow_ne_zero _ hq
  field_simp [hq, hpow]
  ring

/-- For every `w ≥ 2` and `0 ≤ p ≤ 1/2`, the local-commutation survival coefficient
never exceeds the hidden-kernel coefficient `1 - 2p`. -/
theorem recoveryGain_mul_pow_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) {w : ℕ} (hw : 2 ≤ w) :
    recoveryGain p w * (1 - p) ^ w ≤ 1 - 2 * p := by
  rw [recoveryGain_mul_pow_eq (by linarith) (by omega)]
  have h1 : (1 - p) ^ (w - 1) ≤ 1 - p := by
    have hsplit : (1 - p) ^ (w - 1) = (1 - p) * (1 - p) ^ (w - 2) := by
      rw [← pow_succ', show w - 2 + 1 = w - 1 by omega]
    rw [hsplit]
    exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ (by linarith) (by linarith))
  have h2 : (1 - 2 * p) ^ (w - 1) = (1 - 2 * p) * (1 - 2 * p) ^ (w - 2) := by
    rw [← pow_succ', show w - 2 + 1 = w - 1 by omega]
  have h3 : (1 - 2 * p) ^ (w - 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [h2]
  have ha : (1 - 2 * p) * (1 - p) ^ (w - 1) ≤ (1 - 2 * p) * (1 - p) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hb : p * ((1 - 2 * p) * (1 - 2 * p) ^ (w - 2)) ≤ p * (1 - 2 * p) := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by nlinarith) h3
  linarith

theorem two_mul_le_commSlope {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) {w : ℕ} (hw : 2 ≤ w) :
    2 * p ≤ commSlope p w := by
  have h := recoveryGain_mul_pow_le hp hp' hw
  rw [recoveryGain_mul_pow_eq (by linarith) (by omega)] at h
  unfold commSlope
  linarith

theorem commSlope_pos {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w : ℕ} (hw : 2 ≤ w) :
    0 < commSlope p w :=
  lt_of_lt_of_le (by linarith) (two_mul_le_commSlope hp.le hp' hw)

/-- At check weight two, the local-commutation rate ceiling vanishes identically. -/
theorem commCeiling_two {p : ℝ} (hp : 0 < p) :
    commCeiling p 2 = 0 := by
  have hs : commSlope p 2 = 2 * p := by
    unfold commSlope
    norm_num
    ring
  unfold commCeiling
  rw [hs, div_self (by linarith : 2 * p ≠ 0), sub_self]

/-- **Universal strict improvement over Delfosse–Zémor Theorem 3.8.** For every check
weight `w ≥ 2` and every erasure rate `0 < p < 1/2`, `commCeiling p w` is strictly below
`delfosseZemor p w`, with no lower bound on `w * p`. -/
theorem commCeiling_lt_delfosseZemor {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    {w : ℕ} (hw : 2 ≤ w) :
    commCeiling p w < delfosseZemor p w := by
  have hs : 0 < commSlope p w := commSlope_pos hp hp'.le hw
  have hdz_den : 0 < 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) := by
    have h1 : (1 - p) ^ (w - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h2 : (1 - 2 * p) * (1 - p) ^ (w - 1) ≤ 1 - 2 * p :=
      mul_le_of_le_one_right (by linarith) h1
    linarith
  have hdz : delfosseZemor p w = 1 - 2 * p / (1 - (1 - 2 * p) * (1 - p) ^ (w - 1)) := by
    unfold delfosseZemor
    field_simp [hdz_den.ne']
    ring
  have hextra : 0 < p * (1 - 2 * p) ^ (w - 1) := by
    have : 0 < 1 - 2 * p := by linarith
    positivity
  have hlt : commSlope p w < 1 - (1 - 2 * p) * (1 - p) ^ (w - 1) := by
    unfold commSlope
    linarith
  rw [hdz, commCeiling, sub_lt_sub_iff_left]
  exact div_lt_div_of_pos_left (by linarith) hs hlt

theorem commRateSlope_zero {p : ℝ} (hp : p < 1) {w a : ℕ} (hw : 1 ≤ w) (ha : 0 < a) :
    commRateSlope p w a 0 = commSlope p w := by
  have hs0 : slope 0 a ((1 - p) ^ (w - 1)) = 0 := by
    rw [binomialExcess.slope, eq_zero_of_le (show 0 + 1 ≤ a from ha),
      eq_zero_of_le (Nat.zero_le a), sub_zero]
  unfold commRateSlope commSlope
  simp only [hs0, mul_zero, zero_mul, add_zero]
  rw [recoveryGain_mul_pow_eq hp hw]
  ring

theorem commRateCeiling_zero {p : ℝ} (hp : p < 1) {w a : ℕ} (hw : 1 ≤ w) (ha : 0 < a) (γ : ℝ) :
    commRateCeiling p w a 0 γ = commCeiling p w := by
  dsimp only [commRateCeiling, commCeiling]
  rw [commRateSlope_zero hp hw ha, eq_zero_of_le (Nat.zero_le a)]
  simp

theorem commRate_identity {p : ℝ} (w a t : ℕ) {n k r m γ : ℝ}
    (hk : r + k = n) (hm : γ * n = m) (hA : commRateSlope p w a t ≠ 0) :
    2 * p * n - r + recoveryGain p w * checkFloor p w a t r m =
      commRateSlope p w a t * (k - commRateCeiling p w a t γ * n) := by
  set A := commRateSlope p w a t
  have he (x : ℝ) : A * (k - (1 - x / A) * n) = A * (k - n) + x * n := by
    field_simp [hA]
    ring
  dsimp only [commRateCeiling]
  rw [he, ← hm, show k = n - r by linarith]
  unfold A commRateSlope checkFloor
  ring

/-! ### Singleton loss-class lower bound on `commCode` -/

section CommCodeFloor

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
  (b : ι → β) (S : StabCode ι)

private theorem project_eq_zero_of_project_subset {E : Finset β} {j : β} (hj : j ∈ E)
    {x : Symp ι F2} (hx : project b E x = 0) : project b {j} x = 0 := by
  have hsub : sites b {j} ⊆ sites b E := sites_mono b (singleton_subset_iff.2 hj)
  funext k
  cases k with
  | inl i =>
    have hxi := congrFun hx (Sum.inl i)
    by_cases hi : i ∈ sites b {j}
    · simpa [project, hi, hsub hi] using hxi
    · simp [project, hi]
  | inr i =>
    have hxi := congrFun hx (Sum.inr i)
    by_cases hi : i ∈ sites b {j}
    · simpa [project, hi, hsub hi] using hxi
    · simp [project, hi]

variable [Fintype β] [Fintype κ]

/-- Pointwise loss-class bound inside `commCode`: if `v : τ → Symp ι F2` has linearly
independent images under `commBits b g`, all within-class cancellation relations of `v`
inject into the shortened commutation code on `Eᶜ`. -/
theorem sum_relations_le_commDim {τ : Type*} [Fintype τ]
    (g : κ → Symp ι F2) (v : τ → Symp ι F2)
    (hv_mem : ∀ i, v i ∈ S.hat)
    (hli_c : LinearIndependent F2 (commBits b g ∘ v)) (E : Finset β) :
    ∑ D, relations b v D (univ.filter fun i => blocks b (v i) ∩ E = D) ≤
      commDim b S g Eᶜ := by
  have hli_v : LinearIndependent F2 v := hli_c.of_comp (commBits b g)
  let c (i : τ) := blocks b (v i) ∩ E
  have hcongr (D : Finset β) :
      rowNullity F2 (project b D ∘ v) (univ.filter fun i => c i = D) =
        rowNullity F2 (project b E ∘ v) (univ.filter fun i => c i = D) := by
    apply rowNullity.congr
    intro i hi
    rw [← (mem_filter.1 hi).2]
    exact project_inter_blocks b (v i) E
  have hsum := rowNullity.sum_fibers_le F2 (project b E ∘ v) c
  simp_rw [← hcongr] at hsum
  rw [rowNullity.comp_eq F2 v _ hli_v] at hsum
  let W : Submodule F2 (Symp ι F2) := span F2 (Set.range v) ⊓ LinearMap.ker (project b E)
  have hspan_le : span F2 (Set.range v) ≤ S.hat := span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hv_mem i)
  have hmap : W.map (commBits b g) ≤ LinearCode.flagPart Prod.fst (commCode b g S) Eᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    refine (LinearCode.mem_flagPart Prod.fst).2 ⟨⟨x, hspan_le hx.1, rfl⟩, ?_⟩
    rintro ⟨j, m⟩ hj
    have hjE : j ∈ E := by simpa using hj
    rw [commBits_apply, project_eq_zero_of_project_subset b hjE (LinearMap.mem_ker.1 hx.2),
      map_zero]
  have hker : W ⊓ LinearMap.ker (commBits b g) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx.1.1
    have h0 : Finsupp.linearCombination F2 (commBits b g ∘ v) a = 0 := by
      have hm := LinearMap.mem_ker.1 hx.2
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simpa only [Finsupp.sum, map_sum, map_smul, Function.comp_apply] using hm
    have ha := linearIndependent_iff.1 hli_c a h0
    simp [ha]
  have hfin : finrank F2 W = finrank F2 (W.map (commBits b g)) := by
    have hd := Submodule.finrank_map_add_finrank_inf_ker (commBits b g) W
    rw [hker, finrank_bot, add_zero] at hd
    exact hd.symm
  have hle : finrank F2 W ≤ commDim b S g Eᶜ := by
    rw [hfin]
    exact Submodule.finrank_mono hmap
  unfold relations
  exact_mod_cast hsum.trans hle

/-- Expected loss-class bound on `commCode`. -/
theorem sum_classMass_le_meanPart {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : κ → Symp ι F2) (v : τ → Symp ι F2)
    (hv_mem : ∀ i, v i ∈ S.hat)
    (hli_c : LinearIndependent F2 (commBits b g ∘ v))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ D, classMass b v (fun _ => p) D ≤
      LinearCode.meanPart Prod.fst (commCode b g S) (1 - p) := by
  have h (D : Finset β) : classMass b v (fun _ => p) D ≤
      ∑ E, faultWeight (fun _ => p) E * relations b v D
        (univ.filter fun i => blocks b (v i) ∩ E = D) := by
    apply sum_faultWeight_exact_inter_ge (f := relations b v D) _ _ _ (fun _ => hp) (fun _ => hp')
      (fun i => blocks b (v i)) D
    · simp [relations]
    · exact fun _ _ h => Nat.cast_le.2 (rowNullity.mono F2 _ h)
    · intro A B
      unfold relations
      exact_mod_cast rowNullity.supermodular F2 (project b D ∘ v) A B
  refine (sum_le_sum fun D _ => h D).trans ?_
  rw [sum_comm]
  have hcomp := sum_faultWeight_compl (fun _ : β => p)
    (fun E => (commDim b S g E : ℝ))
  unfold LinearCode.meanPart
  change _ ≤ ∑ E, faultWeight (fun _ => 1 - p) E * (commDim b S g E : ℝ)
  rw [← hcomp]
  refine sum_le_sum fun E _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_relations_le_commDim b S g v hv_mem hli_c E)
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp') E)

/-- **Degree-free singleton-class lower bound on `commCode`.** -/
theorem meanPart_commCode_ge_checkFloor (g : κ → Symp ι F2)
    (he : span F2 (Set.range g) = S.hat) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {w : ℕ} (hw : ∀ i, (blocks b (g i)).card ≤ w)
    {a : ℕ} (ha : ∀ j, 2 * (sites b {j}).card ≤ a) (t : ℕ) :
    checkFloor p w a t (finrank F2 (commCode b g S)) (Fintype.card β) ≤
      LinearCode.meanPart Prod.fst (commCode b g S) (1 - p) := by
  classical
  have hcomm_eq : commCode b g S = span F2 (Set.range (commBits b g ∘ g)) := by
    rw [commCode, ← he, Submodule.map_span, ← Set.range_comp]
  let r := finrank F2 (commCode b g S)
  have hr : r = finrank F2 (span F2 (Set.range (commBits b g ∘ g))) := by
    dsimp only [r]
    rw [hcomm_eq]
  obtain ⟨u, hu_mem, _, hli_u⟩ := exists_fun_fin_finrank_span_eq F2
    (Set.range (commBits b g ∘ g))
  choose idx hidx using hu_mem
  let v (i : Fin r) : Symp ι F2 := g (idx (i.cast hr))
  have hv_comp : commBits b g ∘ v = fun i : Fin r => u (i.cast hr) := by
    funext i
    exact hidx (i.cast hr)
  have hli_c : LinearIndependent F2 (commBits b g ∘ v) := by
    rw [hv_comp]
    exact hli_u.comp (fun i : Fin r => i.cast hr) (fun _ _ h => by
      ext; simpa using congrArg Fin.val h)
  have hv_mem (i : Fin r) : v i ∈ S.hat := by
    rw [← he]
    exact subset_span (Set.mem_range_self _)
  have hwv (i : Fin r) : (blocks b (v i)).card ≤ w := hw _
  have hav (j : β) : localRank b v j ≤ a := (localRank_le b v j).trans (ha j)
  let z := (1 - p) ^ (w - 1)
  have hz : 0 ≤ z := pow_nonneg (sub_nonneg.2 hp') _
  have hz' : z ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp)
  have h₁ := sum_le_sum (s := (univ : Finset (Fin r))) fun i _ =>
    short_row_bonus hp hp' (hwv i) (slope_mem hz hz' t a).2
  have h₂ := sum_le_sum (s := (univ : Finset β)) fun j _ =>
    tangent hz hz' t (incident b v j).card a
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib] at h₁ h₂
  rw [sum_incident_card] at h₂
  let D := (univ : Finset β).image fun j => ({j} : Finset β)
  have h0 : (∅ : Finset β) ∉ D := by simp [D]
  have hsub := sum_le_sum_of_subset_of_nonneg (f := classMass b v (fun _ => p))
    (subset_univ (insert ∅ D)) (fun E _ _ =>
      classMass_nonneg b v (fun _ => hp) (fun _ => hp') E)
  rw [sum_insert h0, classMass_empty, sum_image fun _ _ _ _ hxy => singleton_injective hxy] at hsub
  simp only [prod_const] at hsub
  have hprof : (∑ i : Fin r, (1 - p) ^ (blocks b (v i)).card) +
      p * (∑ j, binomialExcess (incident b v j).card a z) ≤
      LinearCode.meanPart Prod.fst (commCode b g S) (1 - p) := by
    rw [mul_sum]
    exact (add_le_add le_rfl (sum_le_sum fun j _ =>
      classMass_singleton_ge b v hp hp' hwv j (hav j))).trans
        (hsub.trans (sum_classMass_le_meanPart b S g v hv_mem hli_c hp hp'))
  simp only [checkFloor, z, r] at h₁ h₂ hprof ⊢
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hp, hprof]

end CommCodeFloor

/-! ### Mean leakage and exponential strong converses -/

section StrongConverses

variable {ι β k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype k] [DecidableEq k] (b : ι → β) {S : StabCode ι}

omit [DecidableEq ι] in
/-- **Combined mean leakage bound** using both local commutation recovery and singleton
loss classes whenever the survival slope does not exceed `1 - 2p`. -/
theorem meanLogical_ge_commRateCeiling {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w a t : ℕ}
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (ha : ∀ j, 2 * (sites b {j}).card ≤ a)
    (hcap : recoveryGain p w * ((1 - p) ^ w + p * slope t a ((1 - p) ^ (w - 1)) * w) ≤ 1 - 2 * p)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β)
    {ε : ℝ} (hgap : (commRateCeiling p w a t γ + ε) * Fintype.card ι ≤ S.numLogical) :
    commRateSlope p w a t * ε * Fintype.card ι ≤
      lossFactor b S * meanLogical b S (fun _ => p) := by
  classical
  obtain ⟨u, he, _⟩ := hM.exists_hat_basis
  let g (i : Fin S.rank) : Symp ι F2 := (M (u i)).toSymp
  have hwg (i : Fin S.rank) : (blocks b (g i)).card ≤ w := hw (u i)
  have hcomm := meanLogical_ge_comm b S g he hwg hp.le hp'
  have hfloor := meanPart_commCode_ge_checkFloor b S g he hp.le (by linarith) hwg ha t
  have hgain : 0 ≤ recoveryGain p w := recoveryGain_nonneg hp.le hp' w
  have hrank : (finrank F2 (commCode b g S) : ℝ) + finrank F2 (hidden b S g) = S.rank := by
    exact_mod_cast commCode_rank b S g
  have hlin : recoveryGain p w * checkFloor p w a t S.rank (Fintype.card β) ≤
      recoveryGain p w * checkFloor p w a t (finrank F2 (commCode b g S)) (Fintype.card β) +
      (1 - 2 * p) * finrank F2 (hidden b S g) := by
    have hdiff : recoveryGain p w * checkFloor p w a t S.rank (Fintype.card β) -
        recoveryGain p w * checkFloor p w a t (finrank F2 (commCode b g S)) (Fintype.card β) =
        recoveryGain p w * ((1 - p) ^ w + p * slope t a ((1 - p) ^ (w - 1)) * w) *
          finrank F2 (hidden b S g) := by
      unfold checkFloor
      rw [← hrank]
      ring
    have hmul := mul_le_mul_of_nonneg_right hcap
      (Nat.cast_nonneg (α := ℝ) (finrank F2 (hidden b S g)))
    linarith only [hdiff, hmul]
  have hApos : 0 < commRateSlope p w a t := by
    unfold commRateSlope
    linarith
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  have hid := commRate_identity (p := p) w a t hk hγ hApos.ne'
  have hcomb : 2 * p * Fintype.card ι - S.rank +
      recoveryGain p w * checkFloor p w a t S.rank (Fintype.card β) ≤
      lossFactor b S * meanLogical b S (fun _ => p) := by
    have hmul := mul_le_mul_of_nonneg_left hfloor hgain
    linarith only [hcomm, hlin, hmul]
  rw [hid] at hcomb
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hgap]) hApos.le).trans hcomb

omit [DecidableEq ι] in
/-- **Pure local-commutation mean leakage bound (`t = 0`).** Requires only `w ≥ 2` and
`0 < p ≤ 1/2`, with no condition on `w * p`, distance, or local rank. -/
theorem meanLogical_ge_commCeiling {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w : ℕ} (hw2 : 2 ≤ w)
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    {ε : ℝ} (hgap : (commCeiling p w + ε) * Fintype.card ι ≤ S.numLogical) :
    commSlope p w * ε * Fintype.card ι ≤
      lossFactor b S * meanLogical b S (fun _ => p) := by
  classical
  let a := 2 * Fintype.card ι + 1
  have ha (j : β) : 2 * (sites b {j}).card ≤ a := by
    have hle : (sites b {j}).card ≤ Fintype.card ι := card_le_univ _
    omega
  have ha0 : 0 < a := by omega
  have hs0 : slope 0 a ((1 - p) ^ (w - 1)) = 0 := by
    rw [binomialExcess.slope, eq_zero_of_le (show 0 + 1 ≤ a from ha0),
      eq_zero_of_le (Nat.zero_le a), sub_zero]
  have hcap : recoveryGain p w * ((1 - p) ^ w + p * slope 0 a ((1 - p) ^ (w - 1)) * w) ≤
      1 - 2 * p := by
    simpa only [hs0, mul_zero, zero_mul, add_zero] using recoveryGain_mul_pow_le hp.le hp' hw2
  by_cases hn : Fintype.card ι = 0
  · rw [hn, Nat.cast_zero, mul_zero]
    have hlf : (0 : ℝ) ≤ lossFactor b S := by exact_mod_cast (Nat.zero_le _)
    have hml : 0 ≤ meanLogical b S (fun _ => p) :=
      sum_nonneg fun E _ => mul_nonneg (faultWeight_nonneg (fun _ => hp.le)
        (fun _ => by linarith) E) (Nat.cast_nonneg _)
    exact mul_nonneg hlf hml
  have hn' : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let γ : ℝ := (Fintype.card β : ℝ) / Fintype.card ι
  have hγ : γ * Fintype.card ι = Fintype.card β := div_mul_cancel₀ _ hn'
  have h := meanLogical_ge_commRateCeiling b hM hp hp' hw ha hcap hγ (ε := ε) (by
    rwa [commRateCeiling_zero (by linarith) (by omega) ha0])
  rwa [commRateSlope_zero (by linarith) (by omega) ha0] at h

/-- **Unconditional grouped strong converse** combining local commutation recovery and
singleton loss classes. No distance hypothesis is required (`lossFactor ≤ 2`). -/
theorem fidelity_le_of_commRateCeiling {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w B t : ℕ}
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    (hcap : recoveryGain p w *
      ((1 - p) ^ w + p * slope t (2 * B) ((1 - p) ^ (w - 1)) * w) ≤ 1 - 2 * p)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (commRateCeiling p w (2 * B) t γ + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (commRateSlope p w (2 * B) t * ε) ^ 2) / (32 * p * B)) := by
  have hApos : 0 < commRateSlope p w (2 * B) t := by
    unfold commRateSlope
    linarith
  have hm := meanLogical_ge_commRateCeiling b hM hp hp' hw
    (fun j => Nat.mul_le_mul_left 2 (hB j)) hcap hγ hgap
  have hlf : (lossFactor b S : ℝ) ≤ 2 := by exact_mod_cast (lossFactor_bounds b S).2
  have hml0 : 0 ≤ meanLogical b S (fun _ => p) :=
    sum_nonneg fun E _ => mul_nonneg (faultWeight_nonneg (fun _ => hp.le)
      (fun _ => by linarith) E) (Nat.cast_nonneg _)
  have hdiv : (commRateSlope p w (2 * B) t * ε / 2) * Fintype.card ι ≤
      meanLogical b S (fun _ => p) := by
    have h2 : commRateSlope p w (2 * B) t * ε * Fintype.card ι ≤
        2 * meanLogical b S (fun _ => p) :=
      hm.trans (mul_le_mul_of_nonneg_right hlf hml0)
    linarith
  have hf := fidelity_le_of_density b hp.le (by linarith) hB U hD
    (by positivity) hdiv
  refine hf.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Sharpened grouped strong converse when single loss groups are correctable**
(`lossFactor = 1`), improving the exponent by a factor of `4`. -/
theorem fidelity_le_of_commRateCeiling_correctable {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    (hc : ∀ j, S.CorrectsErasure (sites b {j}))
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w B t : ℕ}
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    (hcap : recoveryGain p w *
      ((1 - p) ^ w + p * slope t (2 * B) ((1 - p) ^ (w - 1)) * w) ≤ 1 - 2 * p)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (commRateCeiling p w (2 * B) t γ + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (commRateSlope p w (2 * B) t * ε) ^ 2) / (8 * p * B)) := by
  have hApos : 0 < commRateSlope p w (2 * B) t := by
    unfold commRateSlope
    linarith
  have hm := meanLogical_ge_commRateCeiling b hM hp hp' hw
    (fun j => Nat.mul_le_mul_left 2 (hB j)) hcap hγ hgap
  rw [lossFactor_eq_one b S hc, Nat.cast_one, one_mul] at hm
  exact fidelity_le_of_density b hp.le (by linarith) hB U hD (by positivity) hm

/-- **Unconditional grouped strong converse at `t = 0`** using `commCeiling p w`. -/
theorem fidelity_le_of_commCeiling {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w B : ℕ} (hw2 : 2 ≤ w)
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (commCeiling p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (commSlope p w * ε) ^ 2) / (32 * p * B)) := by
  have hApos : 0 < commSlope p w := commSlope_pos hp hp' hw2
  have hm := meanLogical_ge_commCeiling b hM hp hp' hw2 hw hgap
  have hlf : (lossFactor b S : ℝ) ≤ 2 := by exact_mod_cast (lossFactor_bounds b S).2
  have hml0 : 0 ≤ meanLogical b S (fun _ => p) :=
    sum_nonneg fun E _ => mul_nonneg (faultWeight_nonneg (fun _ => hp.le)
      (fun _ => by linarith) E) (Nat.cast_nonneg _)
  have hdiv : (commSlope p w * ε / 2) * Fintype.card ι ≤ meanLogical b S (fun _ => p) := by
    have h2 : commSlope p w * ε * Fintype.card ι ≤ 2 * meanLogical b S (fun _ => p) :=
      hm.trans (mul_le_mul_of_nonneg_right hlf hml0)
    linarith
  have hf := fidelity_le_of_density b hp.le (by linarith) hB U hD (by positivity) hdiv
  refine hf.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Sharpened grouped strong converse at `t = 0`** when single loss groups are correctable. -/
theorem fidelity_le_of_commCeiling_correctable {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    (hc : ∀ j, S.CorrectsErasure (sites b {j}))
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w B : ℕ} (hw2 : 2 ≤ w)
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (commCeiling p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity b (fun _ => p) U D ≤
      exp (-(Fintype.card ι * (commSlope p w * ε) ^ 2) / (8 * p * B)) := by
  have hApos : 0 < commSlope p w := commSlope_pos hp hp' hw2
  have hm := meanLogical_ge_commCeiling b hM hp hp' hw2 hw hgap
  rw [lossFactor_eq_one b S hc, Nat.cast_one, one_mul] at hm
  exact fidelity_le_of_density b hp.le (by linarith) hB U hD (by positivity) hm

/-- **Memoryless i.i.d. strong converse at `commCeiling p w`**, unconditional in distance. -/
theorem entFidelity_iid_le_of_commCeiling {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w : ℕ} (hw2 : 2 ≤ w)
    (hw : ∀ i, (M i).weight ≤ w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (commCeiling p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤
      exp (-(Fintype.card ι * (commSlope p w * ε) ^ 2) / (32 * p)) := by
  have hw' (i : κ) : (blocks id (M i).toSymp).card ≤ w := by rw [blocks_id]; exact hw i
  have h := fidelity_le_of_commCeiling (B := 1) id hM hp hp' hw2 hw' (by simp) hε hgap U hD
  rw [fidelity, channel_map_id hp.le (by linarith)] at h
  simpa only [Nat.cast_one, mul_one] using h

/-- **Memoryless i.i.d. strong converse at `commCeiling p w`** for any code of distance `≥ 2`. -/
theorem entFidelity_iid_le_of_commCeiling_distTwo {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    (hd : S.DistGE 2) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) {w : ℕ} (hw2 : 2 ≤ w)
    (hw : ∀ i, (M i).weight ≤ w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (commCeiling p w + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤
      exp (-(Fintype.card ι * (commSlope p w * ε) ^ 2) / (8 * p)) := by
  have hc (j : ι) : S.CorrectsErasure (sites id {j}) := by
    rw [sites_id]
    exact StabCode.correctsErasure_of_card_lt hd (by simp)
  have hw' (i : κ) : (blocks id (M i).toSymp).card ≤ w := by rw [blocks_id]; exact hw i
  have h := fidelity_le_of_commCeiling_correctable (B := 1) id hM hc hp hp' hw2 hw' (by simp)
    hε hgap U hD
  rw [fidelity, channel_map_id hp.le (by linarith)] at h
  simpa only [Nat.cast_one, mul_one] using h

/-- **Universal grouped exponential strong converse at the Delfosse–Zémor boundary.**
For **every** check block-weight `w ≥ 2`, **every** group size bound `B ≥ 1`, and
**every** erasure rate `0 < p < 1/2` (removing any `B γ ≤ w p` or distance requirement),
every stabilizer code whose checks hit at most `w` loss groups and whose rate meets or
exceeds `delfosseZemor p w` has exponentially decaying grouped fidelity with an explicit
strictly positive exponent. -/
theorem fidelity_le_exp_at_delfosseZemor_all {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) {w B : ℕ} (hw2 : 2 ≤ w) (hB0 : 0 < B)
    (hw : ∀ i, (blocks b (M i).toSymp).card ≤ w)
    (hB : ∀ j, (sites b {j}).card ≤ B)
    (hR : delfosseZemor p w * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let c := (commSlope p w * (delfosseZemor p w - commCeiling p w)) ^ 2 / (32 * p * B)
    0 < c ∧ fidelity b (fun _ => p) U D ≤ exp (-((Fintype.card ι : ℝ) * c)) := by
  have hlt : commCeiling p w < delfosseZemor p w := commCeiling_lt_delfosseZemor hp hp' hw2
  have hslope : 0 < commSlope p w := commSlope_pos hp hp'.le hw2
  have hε : 0 < delfosseZemor p w - commCeiling p w := sub_pos.2 hlt
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 hB0
  refine ⟨by positivity, ?_⟩
  have hgap : (commCeiling p w + (delfosseZemor p w - commCeiling p w)) * Fintype.card ι ≤
      S.numLogical := by
    simpa only [add_sub_cancel] using hR
  have h := fidelity_le_of_commCeiling b hM hp hp'.le hw2 hw hB hε.le hgap U hD
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Universal exponential strong converse at the Delfosse–Zémor boundary.**
For **every** check weight `w ≥ 2` and **every** i.i.d. erasure rate `0 < p < 1/2`
(removing any `w * p ≥ 1` or minimum-distance requirement), every stabilizer code
generated by checks of weight at most `w` whose rate meets or exceeds the Delfosse–Zémor
Theorem 3.8 ceiling `delfosseZemor p w` has exponentially decaying entanglement fidelity
with an explicit strictly positive exponent. -/
theorem entFidelity_iid_le_exp_at_delfosseZemor_all {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) {w : ℕ} (hw2 : 2 ≤ w)
    (hw : ∀ i, (M i).weight ≤ w)
    (hR : delfosseZemor p w * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    let c := (commSlope p w * (delfosseZemor p w - commCeiling p w)) ^ 2 / (32 * p)
    0 < c ∧
      entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 p).map ∘ₗ
        (KrausFamily.single U.toMatrix).map) ≤ exp (-((Fintype.card ι : ℝ) * c)) := by
  have hlt : commCeiling p w < delfosseZemor p w := commCeiling_lt_delfosseZemor hp hp' hw2
  have hslope : 0 < commSlope p w := commSlope_pos hp hp'.le hw2
  have hε : 0 < delfosseZemor p w - commCeiling p w := sub_pos.2 hlt
  refine ⟨by positivity, ?_⟩
  have hgap : (commCeiling p w + (delfosseZemor p w - commCeiling p w)) * Fintype.card ι ≤
      S.numLogical := by
    simpa only [add_sub_cancel] using hR
  have h := entFidelity_iid_le_of_commCeiling hM hp hp'.le hw2 hw hε.le hgap U hD
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

end StrongConverses

/-! ### Concrete finite separations -/

private theorem weightSix_comm_values :
    commRateSlope (1 / 5) 6 2 3 = 67493617031686 / 95367431640625 ∧
    commRateCeiling (1 / 5) 6 2 3 1 = 16311922465734 / 33746808515843 := by
  have h (z : ℝ) : binomialExcess 3 2 z = z ^ 3 ∧
      binomialExcess 4 2 z = 4 * z ^ 3 * (1 - z) + 2 * z ^ 4 := by
    norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
    ring
  simp only [commRateCeiling, commRateSlope, recoveryGain, binomialExcess.slope,
    (h _).1, (h _).2]
  norm_num

/-- At `w = 6, p = 1/5`, combining local commutation recovery with singleton loss classes
pushes the rate ceiling below `0.4834` (versus `0.4951` from singleton loss classes alone
and `0.5021` from Delfosse–Zémor Theorem 3.8). -/
theorem weightSix_comm_separation :
    commRateCeiling (1 / 5) 6 2 3 1 < 4834 / 10000 ∧
      commCeiling (1 / 5) 6 < 4923 / 10000 ∧
      5021 / 10000 < delfosseZemor (1 / 5) 6 := by
  rw [weightSix_comm_values.2]
  norm_num [commCeiling, commSlope, delfosseZemor]

private theorem weightSix_comm_cap :
    recoveryGain (1 / 5) 6 *
      ((1 - (1 / 5 : ℝ)) ^ 6 + (1 / 5) * slope 3 (2 * 1) ((1 - (1 / 5 : ℝ)) ^ (6 - 1)) * 6) ≤
      1 - 2 * (1 / 5 : ℝ) := by
  have h (z : ℝ) : binomialExcess 3 2 z = z ^ 3 ∧
      binomialExcess 4 2 z = 4 * z ^ 3 * (1 - z) + 2 * z ^ 4 := by
    norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
    ring
  simp only [recoveryGain, binomialExcess.slope, (h _).1, (h _).2]
  norm_num

/-- Sharpened unconditional finite separation at `w = 6, p = 1/5`: every stabilizer code
of rate at least `1/2` generated by checks of weight at most `6` satisfies
`F_e ≤ exp(-n / 47000)` (improving `exp(-n / 125000)` with no distance assumption). -/
theorem entFidelity_iid_weightSix_comm {ι k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 5)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 47000) := by
  let ε := 1 / 2 - commRateCeiling (1 / 5) 6 2 3 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightSix_comm_separation.1]
  have hg : (commRateCeiling (1 / 5) 6 (2 * 1) 3 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    norm_num
    linarith
  have hw' (i : κ) : (blocks id (M i).toSymp).card ≤ 6 := by rw [blocks_id]; exact hw i
  have h := fidelity_le_of_commRateCeiling (B := 1) (t := 3) (γ := 1) id hM
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) hw' (by simp) weightSix_comm_cap
    (by simp) hε hg U hD
  rw [fidelity, channel_map_id (by norm_num) (by norm_num)] at h
  refine h.trans (exp_le_exp.mpr ?_)
  unfold ε
  simp only [Nat.cast_one, mul_one]
  rw [weightSix_comm_values.1, weightSix_comm_values.2, neg_div, neg_div, neg_le_neg_iff,
    mul_div_assoc, div_eq_mul_one_div _ 47000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

/-- At distance `d ≥ 2`, the `w = 6, p = 1/5` rate-`1/2` bound sharpens by over `10×`
relative to `entFidelity_iid_weightSix`, to `F_e ≤ exp(-n / 12000)`. -/
theorem entFidelity_iid_weightSix_comm_distTwo {ι k : Type} {κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype k] [DecidableEq k] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hd : S.DistGE 2) (hw : ∀ i, (M i).weight ≤ 6)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 5)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 12000) := by
  let ε := 1 / 2 - commRateCeiling (1 / 5) 6 2 3 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightSix_comm_separation.1]
  have hg : (commRateCeiling (1 / 5) 6 (2 * 1) 3 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    norm_num
    linarith
  have hc (j : ι) : S.CorrectsErasure (sites id {j}) := by
    rw [sites_id]
    exact StabCode.correctsErasure_of_card_lt hd (by simp)
  have hw' (i : κ) : (blocks id (M i).toSymp).card ≤ 6 := by rw [blocks_id]; exact hw i
  have h := fidelity_le_of_commRateCeiling_correctable (B := 1) (t := 3) (γ := 1) id hM hc
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num) hw' (by simp) weightSix_comm_cap
    (by simp) hε hg U hD
  rw [fidelity, channel_map_id (by norm_num) (by norm_num)] at h
  refine h.trans (exp_le_exp.mpr ?_)
  unfold ε
  simp only [Nat.cast_one, mul_one]
  rw [weightSix_comm_values.1, weightSix_comm_values.2, neg_div, neg_div, neg_le_neg_iff,
    mul_div_assoc, div_eq_mul_one_div _ 12000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

private theorem weightFour_tenth_comm_values :
    commRateSlope (1 / 10) 4 2 2 = 67424143 / 312500000 ∧
    commRateCeiling (1 / 10) 4 2 2 1 = 56674143 / 134848286 := by
  have h (z : ℝ) : binomialExcess 2 2 z = 0 ∧ binomialExcess 3 2 z = z ^ 3 := by
    norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
  simp only [commRateCeiling, commRateSlope, recoveryGain, binomialExcess.slope,
    (h _).1, (h _).2]
  norm_num

private theorem weightFour_tenth_comm_cap :
    recoveryGain (1 / 10) 4 *
      ((1 - (1 / 10 : ℝ)) ^ 4 + (1 / 10) * slope 2 (2 * 1) ((1 - (1 / 10 : ℝ)) ^ (4 - 1)) * 4) ≤
      1 - 2 * (1 / 10 : ℝ) := by
  have h (z : ℝ) : binomialExcess 2 2 z = 0 ∧ binomialExcess 3 2 z = z ^ 3 := by
    norm_num [binomialExcess.eq_sum, sum_range_succ, Nat.choose]
  simp only [recoveryGain, binomialExcess.slope, (h _).1, (h _).2]
  norm_num

/-- At `w = 4, p = 1/10`, `w (1 - R_DZ) < 2` so singleton loss classes alone do not
improve Delfosse–Zémor (`> 0.5201`), yet `commCeiling (1/10) 4 < 0.453` beats it by
over `6.7` percentage points, and combining local commutation recovery with singleton
loss classes unlocks `t = 2` to push the rate ceiling below `0.4203` (nearly `10`
percentage points below Delfosse–Zémor). -/
theorem weightFour_tenth_separation :
    commRateCeiling (1 / 10) 4 2 2 1 < 4203 / 10000 ∧
      commCeiling (1 / 10) 4 < 453 / 1000 ∧
      5201 / 10000 < delfosseZemor (1 / 10) 4 := by
  rw [weightFour_tenth_comm_values.2]
  norm_num [commCeiling, commSlope, delfosseZemor]

/-- At erasure rate `1/10`, every stabilizer code of rate at least `1/2` generated by
checks of weight at most `4` satisfies `F_e ≤ exp(-n / 11000)` unconditionally. -/
theorem entFidelity_iid_weightFour_tenth {ι k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 4)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 11000) := by
  let ε := 1 / 2 - commCeiling (1 / 10) 4
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightFour_tenth_separation.2.1]
  have hg : (commCeiling (1 / 10) 4 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_commCeiling hM (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num) (by decide : 2 ≤ 4) hw hε hg U hD).trans (exp_le_exp.mpr ?_)
  unfold ε
  rw [neg_div, neg_div, neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ 11000]
  exact mul_le_mul_of_nonneg_left (by norm_num [commCeiling, commSlope]) (Nat.cast_nonneg _)

/-- At distance `d ≥ 2`, the `w = 4, p = 1/10` rate-`1/2` bound sharpens to
`F_e ≤ exp(-n / 2710)`. -/
theorem entFidelity_iid_weightFour_tenth_distTwo {ι k : Type} {κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype k] [DecidableEq k] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hd : S.DistGE 2) (hw : ∀ i, (M i).weight ≤ 4)
    (hR : Fintype.card ι ≤ 2 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 2710) := by
  let ε := 1 / 2 - commCeiling (1 / 10) 4
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightFour_tenth_separation.2.1]
  have hg : (commCeiling (1 / 10) 4 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : (Fintype.card ι : ℝ) ≤ 2 * S.numLogical := by exact_mod_cast hR
    unfold ε
    linarith
  refine (entFidelity_iid_le_of_commCeiling_distTwo hM hd (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num) (by decide : 2 ≤ 4) hw hε hg U hD).trans (exp_le_exp.mpr ?_)
  unfold ε
  rw [neg_div, neg_div, neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ 2710]
  exact mul_le_mul_of_nonneg_left (by norm_num [commCeiling, commSlope]) (Nat.cast_nonneg _)

/-- Even at rate `9/20 = 0.45` (strictly below `commCeiling (1/10) 4 ≈ 0.4530` as well as
`delfosseZemor (1/10) 4 ≈ 0.5201`), combining local commutation recovery with singleton
loss classes proves `F_e ≤ exp(-n / 78000)` unconditionally for every weight-`4`
stabilizer code at erasure rate `1/10`. -/
theorem entFidelity_iid_weightFour_tenth_rate45 {ι k : Type} {κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype k] [DecidableEq k] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsGeneratedBy M) (hw : ∀ i, (M i).weight ≤ 4)
    (hR : 9 * Fintype.card ι ≤ 20 * S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.pi fun _ : ι => erasureChannel F2 (1 / 10)).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ exp (-(Fintype.card ι : ℝ) / 78000) := by
  let ε := 9 / 20 - commRateCeiling (1 / 10) 4 2 2 1
  have hε : 0 ≤ ε := by unfold ε; linarith only [weightFour_tenth_separation.1]
  have hg : (commRateCeiling (1 / 10) 4 (2 * 1) 2 1 + ε) * Fintype.card ι ≤ S.numLogical := by
    have hc : 9 * (Fintype.card ι : ℝ) ≤ 20 * S.numLogical := by exact_mod_cast hR
    unfold ε
    norm_num
    linarith
  have hw' (i : κ) : (blocks id (M i).toSymp).card ≤ 4 := by rw [blocks_id]; exact hw i
  have h := fidelity_le_of_commRateCeiling (B := 1) (t := 2) (γ := 1) id hM
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) hw' (by simp) weightFour_tenth_comm_cap
    (by simp) hε hg U hD
  rw [fidelity, channel_map_id (by norm_num) (by norm_num)] at h
  refine h.trans (exp_le_exp.mpr ?_)
  unfold ε
  simp only [Nat.cast_one, mul_one]
  rw [weightFour_tenth_comm_values.1, weightFour_tenth_comm_values.2, neg_div, neg_div,
    neg_le_neg_iff, mul_div_assoc, div_eq_mul_one_div _ 78000]
  exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)

end GroupLoss
