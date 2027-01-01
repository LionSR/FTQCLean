/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ClusterMemory
import Mathlib.Probability.Independence.Basic

/-!
# Faults with causes on many scales

The faults have causes `H i l` of every scale `i`: an event `H i l` of the scale `i` can make many
locations faulty together. The events are functions of independent variables `x ξ` with positions in
space-time, and `H i l` depends only on the variables near `l`, on the scale `128^i`.

* `measure_inter_of_dependsOn`: events that depend on disjoint sets of independent variables are
  independent.
* `badAt`: a point is bad on the level `j + 1` if there is a cause of the scale `j + 1` nearby, or
  if the point and a second point at a distance of the scale `j` are both bad on the level `j`.
* `prob_badAt_le`: **if the causes of the scale `i` have probability at most
  `2^(-42 i - 90) exp(-A β^i)`, with `β ≤ 3/2` and `A ≥ 2`, bad points of the level `j` have
  probability at most `2^(-21 j - 60) exp(-A β^j)`.**
* `badAt_of_rest`, `restores_of_no_badAt`: without bad points and causes of high level the sweeping
  machine restores every encoded state.

The recursions for local stochastic noise in this library need the bound `p^|Q|` for every set `Q`
of faults. It does not hold here, because one cause gives many faults.
-/

open Finset MeasureTheory ProbabilityTheory

namespace LocalDecoder.Sweep

/-! ### Independence -/

section Independence

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- An event that depends on the variables in `S` only. -/
def EventOn (S : Set ι) (E : Set (ι → ℝ)) : Prop :=
  ∀ x y : ι → ℝ, (∀ i ∈ S, x i = y i) → (x ∈ E ↔ y ∈ E)

omit [Fintype ι] in
theorem EventOn.mono {S S' : Set ι} {E : Set (ι → ℝ)} (h : EventOn S E) (hS : S ⊆ S') :
    EventOn S' E := fun x y hxy => h x y fun i hi => hxy i (hS hi)

/-- **Events on disjoint sets of variables are independent.** -/
theorem measure_inter_of_dependsOn {S S' : Set ι} (hS : Disjoint S S') {E E' : Set (ι → ℝ)}
    (hE : EventOn S E) (hE' : EventOn S' E') (hm : MeasurableSet E) (hm' : MeasurableSet E') :
    (Measure.pi ν).real (E ∩ E') = (Measure.pi ν).real E * (Measure.pi ν).real E' := by
  classical
  have key : ∀ {S : Set ι} {E : Set (ι → ℝ)}, EventOn S E → MeasurableSet E →
      ∃ F : Set (S.toFinset → ℝ), MeasurableSet F ∧
        E = (fun (x : ι → ℝ) (i : S.toFinset) => x i) ⁻¹' F := by
    intro S E hE hm
    let ext : (S.toFinset → ℝ) → ι → ℝ := fun y i => if h : i ∈ S.toFinset then y ⟨i, h⟩ else 0
    have hext : Measurable ext := Measurable.of_eval fun i => by
      by_cases h : i ∈ S.toFinset
      · simp only [ext, h, dite_true]; exact measurable_pi_apply _
      · simp only [ext, h, dite_false]; exact measurable_const
    refine ⟨ext ⁻¹' E, hext hm, Set.ext fun x => hE _ _ fun i hi => ?_⟩
    simp [ext, hi]
  obtain ⟨F, hF, rfl⟩ := key hE hm
  obtain ⟨F', hF', rfl⟩ := key hE' hm'
  have hind : iIndepFun (fun i (x : ι → ℝ) => x i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h := (hind.indepFun_finset S.toFinset S'.toFinset
    (Set.disjoint_toFinset.2 hS) fun i => measurable_pi_apply i).measure_inter_preimage_eq_mul
      F F' hF hF'
  simp only [measureReal_def, h, ENNReal.toReal_mul]

end Independence

namespace Circuit

open Memory Memory.Invariant Peeling UnionFind
open Toric.Extraction (Slot)

variable {L T : ℕ} [NeZero L] {Ω : Type*}

/-! ### Bad points -/

/-- **Bad points.** `V` is a finite set of points of space-time. -/
def badAt (V : Finset (Pt₂ L)) (H : ℕ → Fin T × Slot L → Set Ω) : ℕ → Pt₂ L → Set Ω
  | 0, u => {x | ∃ l, Nr₂ 2 u (placeOf l) ∧ x ∈ H 0 l}
  | j + 1, u => {x | ∃ l, Nr₂ (4064 * 128 ^ j) u (placeOf l) ∧ x ∈ H (j + 1) l} ∪
      {x | ∃ v ∈ V, (Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) ∧
        x ∈ badAt V H j u ∩ badAt V H j v}

theorem measurableSet_badAt [MeasurableSpace Ω] {V : Finset (Pt₂ L)}
    {H : ℕ → Fin T × Slot L → Set Ω} (hH : ∀ i l, MeasurableSet (H i l)) :
    ∀ j u, MeasurableSet (badAt V H j u) := by
  have h1 : ∀ i (p : Fin T × Slot L → Prop), MeasurableSet {x | ∃ l, p l ∧ x ∈ H i l} := by
    intro i p
    rw [show {x | ∃ l, p l ∧ x ∈ H i l} = ⋃ l, ⋃ _ : p l, H i l by ext x; simp]
    exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => hH i l
  intro j
  induction j with
  | zero => exact fun u => h1 0 _
  | succ j ih =>
    intro u
    refine (h1 (j + 1) _).union ?_
    rw [show {x | ∃ v ∈ V, (Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) ∧
        x ∈ badAt V H j u ∩ badAt V H j v} = ⋃ v ∈ V, ⋃ _ : Nr₂ (4032 * 128 ^ j) u v ∧
          ¬ Nr₂ (64 * 128 ^ j) u v, badAt V H j u ∩ badAt V H j v by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]]
    exact V.measurableSet_biUnion fun v _ => MeasurableSet.iUnion fun _ => (ih u).inter (ih v)

/-- The range of the variables of a cause of the scale `i`. -/
def causeRange : ℕ → ℕ
  | 0 => 0
  | i + 1 => 32 * 128 ^ i

section Prob

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
  {pos : ι → Pt₂ L} {V : Finset (Pt₂ L)} {H : ℕ → Fin T × Slot L → Set (ι → ℝ)}

omit [Fintype ι] in
/-- Badness of the level `j` depends on the variables within the distance `32 · 128^j`. -/
theorem eventOn_badAt (hH : ∀ i l, EventOn {ξ | Nr₂ (causeRange i) (placeOf l) (pos ξ)} (H i l)) :
    ∀ j u, EventOn {ξ | Nr₂ (32 * 128 ^ j) u (pos ξ)} (badAt V H j u) := by
  have h1 : ∀ {i ρ ρ' : ℕ} {u : Pt₂ L} {x y : ι → ℝ}, ρ + causeRange i ≤ ρ' →
      (∀ ξ ∈ {ξ | Nr₂ ρ' u (pos ξ)}, x ξ = y ξ) → ∀ l, Nr₂ ρ u (placeOf l) →
        (x ∈ H i l ↔ y ∈ H i l) := fun hρ hxy l hl =>
    hH _ l _ _ fun ξ hξ => hxy ξ ((hl.trans hξ).mono hρ)
  intro j
  induction j with
  | zero =>
    intro u x y hxy
    exact exists_congr fun l => and_congr_right fun hl => h1 (by simp [causeRange]) hxy l hl
  | succ j ih =>
    intro u x y hxy
    have hp : 128 ^ (j + 1) = 128 * 128 ^ j := by rw [pow_succ, mul_comm]
    have hpos : 0 < 128 ^ j := by positivity
    refine or_congr (exists_congr fun l => and_congr_right fun hl =>
      h1 (by simp only [causeRange]; omega) hxy l hl) (exists_congr fun v =>
        and_congr_right fun _ => and_congr_right fun hv => and_congr (ih u x y fun ξ hξ => hxy ξ ?_)
          (ih v x y fun ξ hξ => hxy ξ ?_))
    · exact (show Nr₂ _ _ _ from hξ).mono (by omega)
    · exact (hv.1.trans hξ).mono (by omega)

/-- The number of locations near a point. -/
theorem card_near_loc_le (u : Pt₂ L) (ρ : ℕ) [DecidablePred fun l : Fin T × Slot L =>
    Nr₂ ρ u (placeOf l)] : #{l : Fin T × Slot L | Nr₂ ρ u (placeOf l)} ≤
      256 * (2 * ρ + 1) ^ 3 := by
  rcases (univ.filter fun l : Fin T × Slot L => Nr₂ ρ u (placeOf l)).eq_empty_or_nonempty
    with h | ⟨l₀, h₀⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  · refine (card_le_card fun l hl => ?_).trans (card_locDist_le l₀ (2 * ρ))
    refine mem_filter.2 ⟨mem_univ _, ptDist_le ?_⟩
    exact ((mem_filter.1 h₀).2.symm.trans (mem_filter.1 hl).2).mono (by omega)

omit [NeZero L] in
theorem card_near_point_le {u : Pt₂ L} {ρ k : ℕ} (hρ : 2 * ρ + 1 ≤ 2 ^ k) (V : Finset (Pt₂ L))
    {p : Pt₂ L → Prop} [DecidablePred p] (hp : ∀ v, p v → Nr₂ ρ u v) :
    #(V.filter p) ≤ 2 ^ (3 * k) := by
  classical
  calc _ ≤ #(V.filter fun v => Nr₂ ρ u v) := card_le_card fun v hv =>
        mem_filter.2 ⟨(mem_filter.1 hv).1, hp v (mem_filter.1 hv).2⟩
    _ ≤ (2 * ρ + 1) ^ 3 := le_trans (le_of_eq (by congr)) (card_near_le₂ V ρ u)
    _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hρ 3
    _ = _ := by rw [← pow_mul, mul_comm]

/-- **The probability of bad points.** -/
theorem prob_badAt_le (hm : ∀ i l, MeasurableSet (H i l))
    (hH : ∀ i l, EventOn {ξ | Nr₂ (causeRange i) (placeOf l) (pos ξ)} (H i l)) {A β : ℝ}
    (hA : 2 ≤ A) (hβ1 : 1 ≤ β) (hβ : β ≤ 3 / 2)
    (hp : ∀ i l, (Measure.pi ν).real (H i l) ≤
      (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i))) :
    ∀ j u, (Measure.pi ν).real (badAt V H j u) ≤
      (2 : ℝ)⁻¹ ^ (21 * j + 60) * Real.exp (-(A * β ^ j)) := by
  classical
  set μ := Measure.pi ν
  -- the first part of the definition
  have hcause : ∀ (i ρ : ℕ) (u : Pt₂ L), 2 * ρ + 1 ≤ 2 ^ (7 * i + 6) →
      μ.real {x | ∃ l, Nr₂ ρ u (placeOf l) ∧ x ∈ H i l} ≤
        2⁻¹ * ((2 : ℝ)⁻¹ ^ (21 * i + 60) * Real.exp (-(A * β ^ i))) := by
    intro i ρ u hρ
    have h1 : {x | ∃ l, Nr₂ ρ u (placeOf l) ∧ x ∈ H i l} =
        ⋃ l ∈ univ.filter fun l : Fin T × Slot L => Nr₂ ρ u (placeOf l), H i l := by
      ext x; simp
    have h2 : (#{l : Fin T × Slot L | Nr₂ ρ u (placeOf l)} : ℝ) ≤ 2 ^ (21 * i + 26) := by
      have : #{l : Fin T × Slot L | Nr₂ ρ u (placeOf l)} ≤ 2 ^ (21 * i + 26) :=
        (card_near_loc_le u ρ).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hρ 3)).trans
          (le_of_eq (by rw [← pow_mul, show 256 = 2 ^ 8 by norm_num, ← pow_add]; congr 1; ring)))
      exact_mod_cast this
    rw [h1]
    calc _ ≤ ∑ l with Nr₂ ρ u (placeOf l), μ.real (H i l) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _l : Fin T × Slot L with Nr₂ ρ u (placeOf _l),
          (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) := sum_le_sum fun l _ => hp i l
      _ ≤ 2 ^ (21 * i + 26) * ((2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i))) := by
          rw [sum_const, nsmul_eq_mul]; gcongr
      _ = 2⁻¹ ^ 4 * ((2 : ℝ)⁻¹ ^ (21 * i + 60) * Real.exp (-(A * β ^ i))) := by
          rw [show 42 * i + 90 = (21 * i + 26) + (4 + (21 * i + 60)) by ring,
            pow_add _ (21 * i + 26), pow_add _ 4, ← mul_assoc, ← mul_assoc,
            ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
            one_mul, mul_assoc]
      _ ≤ _ := by gcongr; norm_num
  intro j
  induction j with
  | zero =>
    intro u
    refine (hcause 0 2 u (by norm_num)).trans ?_
    have : 0 ≤ (2 : ℝ)⁻¹ ^ (21 * 0 + 60) * Real.exp (-(A * β ^ 0)) := by positivity
    linarith
  | succ j ih =>
    intro u
    have hp7 : 128 ^ j = 2 ^ (7 * j) := by rw [pow_mul]; norm_num
    set a := (2 : ℝ)⁻¹ ^ (21 * j + 60) * Real.exp (-(A * β ^ j)) with ha
    have hpair : μ.real {x | ∃ v ∈ V, (Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) ∧
        x ∈ badAt V H j u ∩ badAt V H j v} ≤
          2⁻¹ * ((2 : ℝ)⁻¹ ^ (21 * (j + 1) + 60) * Real.exp (-(A * β ^ (j + 1)))) := by
      have h1 : {x | ∃ v ∈ V, (Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) ∧
          x ∈ badAt V H j u ∩ badAt V H j v} =
          ⋃ v ∈ V.filter fun v => Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v,
            badAt V H j u ∩ badAt V H j v := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_filter, and_assoc]
      have h2 : (#(V.filter fun v => Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) : ℝ) ≤
          2 ^ (21 * j + 39) := by
        have h3 : 2 * (4032 * 128 ^ j) + 1 ≤ 2 ^ (7 * j + 13) := by
          rw [pow_add, ← hp7]
          have : 0 < 128 ^ j := by positivity
          omega
        have : #(V.filter fun v => Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) ≤
            2 ^ (21 * j + 39) :=
          (card_near_point_le (k := 7 * j + 13) h3 V fun v hv => hv.1).trans
            (Nat.pow_le_pow_right two_pos (by omega))
        exact_mod_cast this
      have h4 : ∀ v ∈ V.filter fun v => Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v,
          μ.real (badAt V H j u ∩ badAt V H j v) ≤ a * a := by
        intro v hv
        rw [measure_inter_of_dependsOn (S := {ξ | Nr₂ (32 * 128 ^ j) u (pos ξ)})
          (S' := {ξ | Nr₂ (32 * 128 ^ j) v (pos ξ)}) (Set.disjoint_left.2 fun ξ h h' =>
            (mem_filter.1 hv).2.2 ((Nr₂.trans h (Nr₂.symm h')).mono (by omega)))
          (eventOn_badAt hH j u) (eventOn_badAt hH j v) (measurableSet_badAt hm j u)
          (measurableSet_badAt hm j v)]
        exact mul_le_mul (ih u) (ih v) measureReal_nonneg (by positivity)
      have hexp : Real.exp (-(A * β ^ j)) * Real.exp (-(A * β ^ j)) ≤
          2⁻¹ * Real.exp (-(A * β ^ (j + 1))) := by
        have hb : 1 ≤ β ^ j := one_le_pow₀ hβ1
        have h5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h6 : Real.exp 1 * (Real.exp (-(A * β ^ j)) * Real.exp (-(A * β ^ j))) ≤
            Real.exp (-(A * β ^ (j + 1))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          rw [pow_succ]
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A) (by linarith : (0 : ℝ) ≤ β ^ j),
            mul_le_mul hA hb zero_le_one (by linarith)]
        have h7 : 0 ≤ Real.exp (-(A * β ^ j)) * Real.exp (-(A * β ^ j)) := by positivity
        nlinarith
      rw [h1]
      calc _ ≤ ∑ v ∈ V.filter fun v => Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v,
            μ.real (badAt V H j u ∩ badAt V H j v) := measureReal_biUnion_finset_le _ _
        _ ≤ 2 ^ (21 * j + 39) * (a * a) := by
            refine (sum_le_sum h4).trans ?_
            rw [sum_const, nsmul_eq_mul]
            gcongr
        _ = (2 : ℝ)⁻¹ ^ (21 * (j + 1) + 60) *
              (Real.exp (-(A * β ^ j)) * Real.exp (-(A * β ^ j))) := by
            have h8 : (2 : ℝ) ^ (21 * j + 39) * ((2 : ℝ)⁻¹ ^ (21 * j + 60) *
                (2 : ℝ)⁻¹ ^ (21 * j + 60)) = (2 : ℝ)⁻¹ ^ (21 * (j + 1) + 60) := by
              rw [← pow_add, show 21 * j + 60 + (21 * j + 60) =
                (21 * j + 39) + (21 * (j + 1) + 60) by ring, pow_add _ (21 * j + 39), ← mul_assoc,
                ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
            rw [← h8, ha]; ring
        _ ≤ (2 : ℝ)⁻¹ ^ (21 * (j + 1) + 60) * (2⁻¹ * Real.exp (-(A * β ^ (j + 1)))) := by gcongr
        _ = _ := by ring
    have hfirst := hcause (j + 1) (4064 * 128 ^ j) u (by
      rw [show 7 * (j + 1) + 6 = 7 * j + 13 by ring, pow_add, ← hp7]
      have : 0 < 128 ^ j := by positivity
      omega)
    have := measureReal_union_le (μ := μ)
      {x | ∃ l, Nr₂ (4064 * 128 ^ j) u (placeOf l) ∧ x ∈ H (j + 1) l}
      {x | ∃ v ∈ V, (Nr₂ (4032 * 128 ^ j) u v ∧ ¬ Nr₂ (64 * 128 ^ j) u v) ∧
        x ∈ badAt V H j u ∩ badAt V H j v}
    change μ.real (_ ∪ _) ≤ _
    linarith

end Prob

/-! ### The decoder -/

/-- **A point that remains after `j` levels is bad, or near a cause of a larger scale.** -/
theorem badAt_of_rest {V E : Finset (Pt₂ L)} (hEV : E ⊆ V) {H : ℕ → Fin T × Slot L → Set Ω} {x : Ω}
    (hE : ∀ p ∈ E, ∃ l, Nr₂ 2 p (placeOf l) ∧ ∃ i, x ∈ H i l) (j : ℕ) :
    ∀ u ∈ rest E j, x ∈ badAt V H j u ∨
      ∃ i > j, ∃ l, Nr₂ (32 * 128 ^ j) u (placeOf l) ∧ x ∈ H i l := by
  induction j with
  | zero =>
    intro u hu
    obtain ⟨l, h1, i, h2⟩ := hE u hu
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact .inl ⟨l, h1, h2⟩
    · exact .inr ⟨i, hi, l, h1.mono (by norm_num), h2⟩
  | succ j ih =>
    intro u hu
    obtain ⟨hu', v, hv, h1, h2⟩ := mem_rest_succ.1 hu
    have hp : 128 ^ (j + 1) = 128 * 128 ^ j := by rw [pow_succ, mul_comm]
    have hlarge : (∃ i > j, ∃ l, Nr₂ (4064 * 128 ^ j) u (placeOf l) ∧ x ∈ H i l) →
        x ∈ badAt V H (j + 1) u ∨
          ∃ i > j + 1, ∃ l, Nr₂ (32 * 128 ^ (j + 1)) u (placeOf l) ∧ x ∈ H i l := by
      rintro ⟨i, hi, l, h3, h4⟩
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hi'
      · exact .inl (.inl ⟨l, h3, h4⟩)
      · exact .inr ⟨i, hi', l, h3.mono (by omega), h4⟩
    rcases ih u hu' with h3 | ⟨i, hi, l, h3, h4⟩
    · rcases ih v hv with h4 | ⟨i, hi, l, h4, h5⟩
      · exact .inl (.inr ⟨v, hEV (rest_anti E (Nat.zero_le j) hv), ⟨h1, h2⟩, h3, h4⟩)
      · exact hlarge ⟨i, hi, l, (h1.trans h4).mono (by omega), h5⟩
    · exact hlarge ⟨i, hi, l, h3.mono (by omega), h4⟩

/-- The points of space-time that can have errors. -/
def spaceTime (L T : ℕ) [NeZero L] : Finset (Pt₂ L) := range (T + 1) ×ˢ univ

theorem not_circuitFails_of_no_badAt {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {H : ℕ → Fin T × Slot L → Set Ω} {x : Ω} {Φ : Finset (Fin T × Slot L)}
    (hΦ : ∀ l ∈ Φ, ∃ i, x ∈ H i l) (hbad : ∀ u ∈ spaceTime L T,
      x ∉ badAt (spaceTime L T) H (m + 1) u)
    (hlarge : ∀ i > m + 1, ∀ l, x ∉ H i l) {hs : List (List (Toric.Extraction.Fault L))}
    {Φ' : Finset (Fin T × Slot L)} (hat : At Φ' hs)
    (hnear : ∀ l ∈ Φ', ∃ l' ∈ Φ, Nr₂ 1 (placeOf l) (placeOf l')) :
    ¬ CircuitFails (planeSweeper m) (2000 * 128 ^ m + 30) T (errorsOf hs) := by
  classical
  rw [circuitFails_iff]
  set Ψ : Finset (Fault 2 L T) := univ.filter fun f => phen (errorsOf hs) T f = 1 with hΨ
  have e : F2.indicator Ψ = phen (errorsOf hs) T := by
    funext f
    unfold F2.indicator
    rcases F2.eq_zero_or_eq_one (phen (errorsOf hs) T f) with h0 | h0
    · rw [ite_eq_right (by simp [hΨ, h0]), h0]
    · rw [ite_eq_left (by simp [hΨ, h0]), h0]
  have hE : ∀ p ∈ Ψ.image point₂, ∃ l, Nr₂ 2 p (placeOf l) ∧ ∃ i, x ∈ H i l := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hp
    obtain ⟨l, hl, hfl⟩ := cause (compat_errorsOf hat) (mem_filter.1 hf).2
    obtain ⟨l₀, hl₀, rfl⟩ := mem_image.1 hl
    obtain ⟨l', hl', h2⟩ := hnear l₀ hl₀
    have h1 := near_of_touch hfl
    rw [site_locOf, round_locOf] at h1
    exact ⟨l', h1.trans h2, hΦ l' hl'⟩
  have hEV : Ψ.image point₂ ⊆ spaceTime L T := fun p hp => by
    obtain ⟨f, -, rfl⟩ := mem_image.1 hp
    exact mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (point_le₂ f)), mem_univ _⟩
  have hrest : rest (Ψ.image point₂) (m + 1) = ∅ := eq_empty_of_forall_notMem fun u hu => by
    rcases badAt_of_rest hEV hE (m + 1) u hu with h | ⟨i, hi, l, -, h⟩
    · exact hbad u (hEV (rest_anti _ (Nat.zero_le _) hu)) h
    · exact hlarge i hi l h
  rw [← e]
  refine planeSweeper_corrects hL (hierarchy_rest hrest) (fun q hq => on_faults₂ hq) fun q hq => ?_
  obtain ⟨f, -, rfl⟩ := mem_image.1 (show q ∈ Ψ.image point₂ from hq)
  exact point_le₂ f

/-- **Without bad points of the level `m + 1` and causes of larger scales, two copies of the machine
restore every encoded state.** -/
theorem restores_of_no_badAt (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {H : ℕ → Fin T × Slot L → Set Ω} {x : Ω} {Φ : Finset (Fin T × Slot L)}
    (hΦ : ∀ l ∈ Φ, ∃ i, x ∈ H i l) (hbad : ∀ u ∈ spaceTime L T,
      x ∉ badAt (spaceTime L T) H (m + 1) u)
    (hlarge : ∀ i > m + 1, ∀ l, x ∉ H i l) :
    ¬ PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ := by
  classical
  rintro ⟨hs, hat, hf⟩
  refine hf (restores_of_not_fails h2 hat.length_eq
    (not_circuitFails_of_no_badAt hL hΦ hbad hlarge hat fun l hl => ⟨l, hl, nr₂_refl _ _⟩)
    (not_circuitFails_of_no_badAt hL hΦ hbad hlarge hat.dual fun l hl => ?_))
  obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
  exact ⟨l', hl', near_dual l'⟩

end Circuit

end LocalDecoder.Sweep
