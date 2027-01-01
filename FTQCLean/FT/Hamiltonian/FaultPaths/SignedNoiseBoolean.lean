/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoise
import FTQCLean.FT.Hamiltonian.NonMarkovian.LevelReduction

/-!
# Boolean functions of events in disjoint regions, with signed weights

`SignedNoise.expands_one_two` expands the events "one of many" and "two of many" for events in
disjoint regions. Here the same is done for **any** Boolean function `g` of the set of the events
that occur: the indicator of `g` is a polynomial in the indicators of the events, with the Möbius
coefficients `a T = ∑_{U ⊆ T} (-1)^{|T| - |U|} [g U]`, and products of events in disjoint regions
multiply their weights.

The case used for the box hierarchy with forced faults
(`docs/research/baths/quantum_dephasing_bath.md`, route B) is "two bad children that are not
adjacent": then `a T = 0` unless `T` itself contains two children that are not adjacent, so that
every term of the expansion contains such a pair.

## Main statements

* `SignedNoise.expands_prod`: the product of events in disjoint regions.
* `SignedNoise.expands_sum`, `SignedNoise.Expands.smul`: sums and multiples.
* `SignedNoise.expands_boolean`: **a Boolean function `g` of the events has an expansion of weight
  `∑_{T ⊆ B} |a T| ∏_{c ∈ T} w c`.**
* `SignedNoise.expands_monotone`: for an increasing `g`, the weight is at most
  `∑_{T ⊆ B, g T} 2 ^ #T ∏_{c ∈ T} w c`: only sets `T` on which `g` holds contribute.
-/

open Finset

namespace SignedNoise

variable {Loc β ι : Type*} {p : ℝ}

theorem expands_one : Expands p (∅ : Set Loc) (fun _ => 1) 1 :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => ∅, fun _ _ h => by simp at h,
    fun Φ => by simp [ind_true], by simp⟩

theorem Expands.smul {V : Set Loc} {f : Finset Loc → ℝ} {ε : ℝ} (a : ℝ) (h : Expands p V f ε) :
    Expands p V (fun Φ => a * f Φ) (|a| * ε) := by
  obtain ⟨κ, _, b, S, h1, h2, h3⟩ := h
  refine ⟨κ, inferInstance, fun i => a * b i, S, h1, fun Φ => ?_, ?_⟩
  · change a * f Φ = _
    rw [h2 Φ, mul_sum]; exact sum_congr rfl fun i _ => by ring
  · calc ∑ i, |a * b i| * p ^ #(S i) = |a| * ∑ i, |b i| * p ^ #(S i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [abs_mul]; ring
      _ ≤ |a| * ε := mul_le_mul_of_nonneg_left h3 (abs_nonneg a)

theorem expands_sum {V : Set Loc} {f : ι → Finset Loc → ℝ} {ε : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Expands p V (f i) (ε i)) :
    Expands p V (fun Φ => ∑ i ∈ s, f i Φ) (∑ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (expands_zero (p := p) (V := V))
  | insert i s hi ih =>
    have h1 := (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    refine (h1.congr fun Φ => by rw [sum_insert hi]).mono (Set.Subset.refl _) ?_
    rw [sum_insert hi]

variable {P : β → Finset Loc → Prop} {R : β → Set Loc} {w : β → ℝ}

/-- **The product of events in disjoint regions.** -/
theorem expands_prod (hp : 0 ≤ p) (T : Finset β)
    (hP : ∀ c ∈ T, Expands p (R c) (fun Φ => ind (P c Φ)) (w c))
    (hR : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → Disjoint (R c) (R c')) :
    Expands p {l | ∃ c ∈ T, l ∈ R c} (fun Φ => ∏ c ∈ T, ind (P c Φ)) (∏ c ∈ T, w c) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (expands_one.congr fun Φ => by simp).mono (by simp) (by simp)
  | insert b T hb ih =>
    have h1 := ih (fun c hc => hP c (mem_insert_of_mem hc)) fun c hc c' hc' =>
      hR c (mem_insert_of_mem hc) c' (mem_insert_of_mem hc')
    have hx := hP b (mem_insert_self _ _)
    have hdis : Disjoint (R b) {l | ∃ c ∈ T, l ∈ R c} := by
      refine Set.disjoint_left.2 fun l hl hl' => ?_
      obtain ⟨c, hc, hlc⟩ := hl'
      exact Set.disjoint_left.1 (hR b (mem_insert_self _ _) c (mem_insert_of_mem hc)
        fun h => hb (h ▸ hc)) hl hlc
    have h2 := hx.mul hp h1 hdis
    refine (h2.congr fun Φ => by rw [prod_insert hb]).mono ?_ (by rw [prod_insert hb])
    rintro l (hl | ⟨c, hc, hl⟩)
    · exact ⟨b, mem_insert_self _ _, hl⟩
    · exact ⟨c, mem_insert_of_mem hc, hl⟩

/-- The Möbius coefficient of the set `T` for the Boolean function `g`. -/
noncomputable def moebius (g : Finset β → Prop) (T : Finset β) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ (#T - #U) * ind (g U)

/-- **A Boolean function of events in disjoint regions.** The indicator of `g` of the set of the
events that occur has an expansion of weight `∑_{T ⊆ B} |moebius g T| ∏_{c ∈ T} w c`. -/
theorem expands_boolean (hp : 0 ≤ p) (B : Finset β)
    (hP : ∀ c ∈ B, Expands p (R c) (fun Φ => ind (P c Φ)) (w c))
    (hR : ∀ c ∈ B, ∀ c' ∈ B, c ≠ c' → Disjoint (R c) (R c')) (g : Finset β → Prop)
    [∀ Φ, DecidablePred (P · Φ)] :
    Expands p {l | ∃ c ∈ B, l ∈ R c} (fun Φ => ind (g (B.filter (P · Φ))))
      (∑ T ∈ B.powerset, |moebius g T| * ∏ c ∈ T, w c) := by
  classical
  have h := expands_sum (V := {l | ∃ c ∈ B, l ∈ R c}) B.powerset fun T hT =>
    ((expands_prod hp T (fun c hc => hP c (mem_powerset.1 hT hc)) fun c hc c' hc' =>
      hR c (mem_powerset.1 hT hc) c' (mem_powerset.1 hT hc')).smul (moebius g T)).mono
        (fun l ⟨c, hc, hl⟩ => ⟨c, mem_powerset.1 hT hc, hl⟩) le_rfl
  refine h.congr fun Φ => ?_
  -- Möbius inversion on the subsets of the set of the events that occur
  set X := B.filter (P · Φ) with hX
  have hprod : ∀ T ∈ B.powerset, ∏ c ∈ T, ind (P c Φ) = if T ⊆ X then 1 else 0 := by
    intro T hT
    split_ifs with hTX
    · exact prod_eq_one fun c hc => ind_true (mem_filter.1 (hTX hc)).2
    · obtain ⟨c, hc, hcX⟩ := not_subset.1 hTX
      have : ¬ P c Φ := fun h => hcX (mem_filter.2 ⟨mem_powerset.1 hT hc, h⟩)
      exact prod_eq_zero hc (ind_false this)
  have hsub : B.powerset.filter (· ⊆ X) = X.powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (filter_subset _ _), h⟩⟩
  symm
  calc ∑ T ∈ B.powerset, moebius g T * ∏ c ∈ T, ind (P c Φ)
      = ∑ T ∈ B.powerset, if T ⊆ X then moebius g T else 0 := by
        refine sum_congr rfl fun T hT => ?_
        rw [hprod T hT]; split_ifs <;> ring
    _ = ∑ T ∈ X.powerset, moebius g T := by rw [← sum_filter, hsub]
    _ = ind (g X) := AmplitudeRep.sum_powerset_moebius (fun U => ind (g U)) X

theorem abs_moebius_le (g : Finset β → Prop) (T : Finset β) : |moebius g T| ≤ 2 ^ #T := by
  unfold moebius
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ U ∈ T.powerset, |(-1 : ℝ) ^ (#T - #U) * ind (g U)| ≤ ∑ U ∈ T.powerset, (1 : ℝ) := by
        refine sum_le_sum fun U _ => ?_
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        by_cases h : g U
        · rw [ind_true h, abs_one]
        · rw [ind_false h, abs_zero]; norm_num
    _ = 2 ^ #T := by rw [sum_const, card_powerset]; simp

theorem moebius_eq_zero {g : Finset β → Prop} (hg : ∀ U V, U ⊆ V → g U → g V) {T : Finset β}
    (hT : ¬ g T) : moebius g T = 0 := by
  unfold moebius
  exact sum_eq_zero fun U hU => by
    rw [ind_false fun h => hT (hg U T (mem_powerset.1 hU) h), mul_zero]

/-- **An increasing Boolean function of events in disjoint regions**: only the sets `T` on which
`g` holds contribute, each with the weight `2 ^ #T ∏_{c ∈ T} w c`. -/
theorem expands_monotone (hp : 0 ≤ p) (B : Finset β)
    (hP : ∀ c ∈ B, Expands p (R c) (fun Φ => ind (P c Φ)) (w c)) (hw : ∀ c ∈ B, 0 ≤ w c)
    (hR : ∀ c ∈ B, ∀ c' ∈ B, c ≠ c' → Disjoint (R c) (R c')) (g : Finset β → Prop)
    [DecidablePred g] (hg : ∀ U V, U ⊆ V → g U → g V) [∀ Φ, DecidablePred (P · Φ)] :
    Expands p {l | ∃ c ∈ B, l ∈ R c} (fun Φ => ind (g (B.filter (P · Φ))))
      (∑ T ∈ B.powerset with g T, 2 ^ #T * ∏ c ∈ T, w c) := by
  refine (expands_boolean hp B hP hR g).mono (Set.Subset.refl _) ?_
  rw [sum_filter]
  refine sum_le_sum fun T hT => ?_
  have hprod : 0 ≤ ∏ c ∈ T, w c := prod_nonneg fun c hc => hw c (mem_powerset.1 hT hc)
  split_ifs with hgT
  · exact mul_le_mul_of_nonneg_right (abs_moebius_le g T) hprod
  · rw [moebius_eq_zero hg hgT, abs_zero, zero_mul]

end SignedNoise
