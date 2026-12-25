/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Independent faults with some locations forced

Under the independent law `faultWeight p`, the event that all locations of `S` are faulty and no
location of `Z` is faulty has probability `∏_S p ∏_Z (1 - p)`, and conditioned on it the law is
`faultWeight (force p S Z)`, with rate `1` on `S` and `0` on `Z`. The identity holds pointwise.

The second-order Bonferroni inequality bounds the probability of a union from below by the sum of
the probabilities minus the sum over pairs.

## Main results

* `faultWeight_forced`: the pointwise identity.
* `sum_faultWeight_forced`: the probability of the forced event.
* `sum_faultWeight_exists_ge`: the Bonferroni bound.
-/

open Finset

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

private theorem iteT' {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem iteF' {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-- The rates with `S` forced faulty and `Z` forced fault-free. -/
def force (p : Loc → ℝ) (S Z : Finset Loc) (l : Loc) : ℝ :=
  if l ∈ S then 1 else if l ∈ Z then 0 else p l

/-- **Forcing locations is conditioning.** -/
theorem faultWeight_forced (p : Loc → ℝ) {S Z : Finset Loc} (hSZ : Disjoint S Z)
    (Φ : Finset Loc) :
    (if S ⊆ Φ ∧ Disjoint Z Φ then faultWeight p Φ else 0) =
      (∏ l ∈ S, p l) * (∏ l ∈ Z, (1 - p l)) * faultWeight (force p S Z) Φ := by
  unfold faultWeight
  split_ifs with h
  · obtain ⟨hS, hZ⟩ := h
    have hZc : Z ⊆ Φᶜ := fun l hl => mem_compl.2 (disjoint_left.1 hZ hl)
    rw [← prod_sdiff hS, ← prod_sdiff hZc, ← prod_sdiff (s₁ := S) (s₂ := Φ) hS,
      ← prod_sdiff (s₁ := Z) (s₂ := Φᶜ) hZc]
    have h1 : ∏ l ∈ S, force p S Z l = 1 := prod_eq_one fun l hl => by simp [force, hl]
    have h2 : ∏ l ∈ Z, (1 - force p S Z l) = 1 := prod_eq_one fun l hl => by
      simp [force, hl, disjoint_right.1 hSZ hl]
    have h3 : ∏ l ∈ Φ \ S, force p S Z l = ∏ l ∈ Φ \ S, p l := prod_congr rfl fun l hl => by
      rw [mem_sdiff] at hl
      have hlZ : l ∉ Z := fun h => disjoint_left.1 hZ h hl.1
      simp [force, hl.2, hlZ]
    have h4 : ∏ l ∈ Φᶜ \ Z, (1 - force p S Z l) = ∏ l ∈ Φᶜ \ Z, (1 - p l) :=
      prod_congr rfl fun l hl => by
        rw [mem_sdiff, mem_compl] at hl
        have hlS : l ∉ S := fun h => hl.1 (hS h)
        simp [force, hl.2, hlS]
    rw [h1, h2, h3, h4]
    ring
  · rw [not_and_or] at h
    rcases h with h | h
    · obtain ⟨l, hlS, hlΦ⟩ := not_subset.1 h
      have : ∏ l ∈ Φᶜ, (1 - force p S Z l) = 0 :=
        prod_eq_zero (mem_compl.2 hlΦ) (by simp [force, hlS])
      rw [this]; ring
    · obtain ⟨l, hlZ, hlΦ⟩ := not_disjoint_iff.1 h
      have : ∏ l ∈ Φ, force p S Z l = 0 :=
        prod_eq_zero hlΦ (by simp [force, hlZ, disjoint_right.1 hSZ hlZ])
      rw [this]; ring

/-- **The probability of the forced event.** -/
theorem sum_faultWeight_forced (p : Loc → ℝ) {S Z : Finset Loc} (hSZ : Disjoint S Z) :
    ∑ Φ with S ⊆ Φ ∧ Disjoint Z Φ, faultWeight p Φ = (∏ l ∈ S, p l) * ∏ l ∈ Z, (1 - p l) := by
  rw [sum_filter]
  simp_rw [faultWeight_forced p hSZ]
  rw [← mul_sum, sum_faultWeight, mul_one]

/-- **The forced event together with an event `B`**: its probability is the probability of the
forced event times the probability of `B` under the forced rates. -/
theorem sum_faultWeight_forced_and (p : Loc → ℝ) {S Z : Finset Loc} (hSZ : Disjoint S Z)
    (B : Finset Loc → Prop) [DecidablePred B] :
    ∑ Φ with (S ⊆ Φ ∧ Disjoint Z Φ) ∧ B Φ, faultWeight p Φ =
      (∏ l ∈ S, p l) * (∏ l ∈ Z, (1 - p l)) * ∑ Φ with B Φ, faultWeight (force p S Z) Φ := by
  rw [sum_filter, sum_filter, mul_sum]
  refine sum_congr rfl fun Φ _ => ?_
  have := faultWeight_forced p hSZ Φ
  by_cases hB : B Φ
  · rw [iteT' hB, ← this]
    by_cases hF : S ⊆ Φ ∧ Disjoint Z Φ
    · rw [iteT' ⟨hF, hB⟩, iteT' hF]
    · rw [iteF' (fun h => hF h.1), iteF' hF]
  · rw [iteF' (fun h => hB h.2), iteF' hB, mul_zero]


/-- Pointwise Bonferroni for `0/1` values. -/
theorem bonferroni_pointwise (a : ℕ → ℝ) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    ∀ m : ℕ, ∑ i ∈ range m, a i - ∑ j ∈ range m, ∑ i ∈ range j, a i * a j ≤
      if ∃ i < m, a i = 1 then 1 else 0
  | 0 => by simp
  | m + 1 => by
    have ih := bonferroni_pointwise a ha m
    have hS0 : 0 ≤ ∑ i ∈ range m, a i := sum_nonneg fun i _ => by
      rcases ha i with h | h <;> simp [h]
    rw [sum_range_succ, sum_range_succ, ← sum_mul]
    by_cases hex : ∃ i < m, a i = 1
    · obtain ⟨i, hi, hai⟩ := hex
      have hS1 : 1 ≤ ∑ i ∈ range m, a i := by
        rw [← hai]
        exact single_le_sum (fun j _ => by rcases ha j with h | h <;> simp [h])
          (mem_range.2 hi)
      rw [iteT' ⟨i, hi, hai⟩] at ih
      rw [iteT' ⟨i, by omega, hai⟩]
      rcases ha m with h | h <;> rw [h] <;> nlinarith
    · rw [iteF' hex] at ih
      have hS : ∑ i ∈ range m, a i = 0 := sum_eq_zero fun i hi => by
        rcases ha i with h | h
        · exact h
        · exact absurd ⟨i, mem_range.1 hi, h⟩ hex
      have hQ : ∑ j ∈ range m, ∑ i ∈ range j, a i * a j ≥ 0 := sum_nonneg fun j _ =>
        sum_nonneg fun i _ => by
          rcases ha i with h | h <;> rcases ha j with h' | h' <;> rw [h, h'] <;> norm_num
      rcases ha m with h | h
      · have hno : ¬ ∃ i < m + 1, a i = 1 := by
          rintro ⟨i, hi, hai⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact hex ⟨i, hi, hai⟩
          · rw [h] at hai; norm_num at hai
        rw [iteF' hno, h, hS]; linarith
      · rw [iteT' ⟨m, by omega, h⟩, h, hS]; linarith

omit [DecidableEq Loc] in
/-- **Second-order Bonferroni inequality** for a weight `w ≥ 0`. -/
theorem sum_exists_ge_bonferroni (m : ℕ) (A : ℕ → Finset Loc → Prop) [∀ i, DecidablePred (A i)]
    (w : Finset Loc → ℝ) (hw : ∀ Φ, 0 ≤ w Φ) :
    ∑ i ∈ range m, (∑ Φ with A i Φ, w Φ) -
        ∑ j ∈ range m, ∑ i ∈ range j, ∑ Φ with A i Φ ∧ A j Φ, w Φ ≤
      ∑ Φ with ∃ i < m, A i Φ, w Φ := by
  classical
  set a : Finset Loc → ℕ → ℝ := fun Φ i => if A i Φ then 1 else 0
  have e1 : ∑ i ∈ range m, (∑ Φ with A i Φ, w Φ) = ∑ Φ, w Φ * ∑ i ∈ range m, a Φ i := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Φ _ => sum_congr rfl fun i _ => ?_
    simp only [a]; split_ifs <;> simp
  have e2 : ∑ j ∈ range m, ∑ i ∈ range j, ∑ Φ with A i Φ ∧ A j Φ, w Φ =
      ∑ Φ, w Φ * ∑ j ∈ range m, ∑ i ∈ range j, a Φ i * a Φ j := by
    simp_rw [sum_filter, mul_sum]
    calc ∑ j ∈ range m, ∑ i ∈ range j, ∑ Φ, (if A i Φ ∧ A j Φ then w Φ else 0)
        = ∑ j ∈ range m, ∑ Φ, ∑ i ∈ range j, (if A i Φ ∧ A j Φ then w Φ else 0) :=
          sum_congr rfl fun j _ => sum_comm
      _ = ∑ Φ, ∑ j ∈ range m, ∑ i ∈ range j, (if A i Φ ∧ A j Φ then w Φ else 0) := sum_comm
      _ = _ := sum_congr rfl fun Φ _ => sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
          simp only [a]; split_ifs <;> simp_all
  have e3 : ∑ Φ with ∃ i < m, A i Φ, w Φ =
      ∑ Φ, w Φ * (if ∃ i < m, a Φ i = 1 then 1 else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    have : (∃ i < m, a Φ i = 1) ↔ ∃ i < m, A i Φ := by
      simp only [a]
      constructor
      · rintro ⟨i, hi, h⟩; refine ⟨i, hi, ?_⟩; by_contra hc; simp [hc] at h
      · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by simp [h]⟩
    by_cases h : ∃ i < m, A i Φ
    · rw [iteT' h, iteT' (this.2 h), mul_one]
    · rw [iteF' h, iteF' (fun h' => h (this.1 h')), mul_zero]
  rw [e1, e2, e3, ← sum_sub_distrib]
  refine sum_le_sum fun Φ _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw Φ)
  exact bonferroni_pointwise (a Φ) (fun i => by simp only [a]; split_ifs <;> simp) m

/-- **Marginalization.** An event that depends only on the faults inside `U` has the same
probability under `faultWeight r` as under the independent law on `U` alone. -/
theorem sum_faultWeight_restrict (r : Loc → ℝ) (U : Finset Loc) (P : Finset Loc → Prop)
    [DecidablePred P] :
    ∑ Φ with P (Φ ∩ U), faultWeight r Φ =
      ∑ Ψ : Finset U with P (Ψ.map (Function.Embedding.subtype _)),
        faultWeight (fun x : U => r x) Ψ := by
  classical
  -- fibre over `A = Φ ∩ U`
  have hfib : ∀ A ∈ U.powerset, ∑ Φ with Φ ∩ U = A, faultWeight r Φ =
      (∏ l ∈ A, r l) * ∏ l ∈ U \ A, (1 - r l) := by
    intro A hA
    rw [mem_powerset] at hA
    rw [← sum_faultWeight_forced r (disjoint_sdiff : Disjoint A (U \ A))]
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun x hx => (mem_inter.1 (h ▸ hx)).1, disjoint_left.2 fun x hx hxΦ => ?_⟩
      rw [mem_sdiff] at hx
      exact hx.2 (h ▸ mem_inter.2 ⟨hxΦ, hx.1⟩)
    · rintro ⟨h1, h2⟩
      ext x
      simp only [mem_inter]
      constructor
      · rintro ⟨hxΦ, hxU⟩
        by_contra hxA
        exact disjoint_left.1 h2 (mem_sdiff.2 ⟨hxU, hxA⟩) hxΦ
      · intro hx; exact ⟨h1 hx, hA hx⟩
  calc ∑ Φ with P (Φ ∩ U), faultWeight r Φ
      = ∑ A ∈ U.powerset with P A, ∑ Φ with Φ ∩ U = A, faultWeight r Φ := by
        rw [sum_filter, sum_filter]
        rw [← sum_fiberwise_of_maps_to (s := univ) (t := U.powerset) (g := fun Φ => Φ ∩ U)
          (fun Φ _ => mem_powerset.2 inter_subset_right)]
        refine sum_congr rfl fun A _ => ?_
        rw [sum_filter, sum_filter]
        split_ifs with hPA
        · refine sum_congr rfl fun Φ _ => ?_
          by_cases h1 : Φ ∩ U = A <;> simp [h1, hPA]
        · refine sum_eq_zero fun Φ _ => ?_
          by_cases h1 : Φ ∩ U = A <;> simp [h1, hPA]
    _ = ∑ A ∈ U.powerset with P A, (∏ l ∈ A, r l) * ∏ l ∈ U \ A, (1 - r l) :=
        sum_congr rfl fun A hA => hfib A (mem_filter.1 hA).1
    _ = _ := by
        refine sum_nbij' (fun A => A.subtype (· ∈ U))
          (fun Ψ => Ψ.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
        · intro A hA
          simp only [mem_filter, mem_powerset, mem_univ, true_and] at hA ⊢
          rw [Finset.subtype_map_of_mem fun x hx => hA.1 hx]; exact hA.2
        · intro Ψ hΨ
          simp only [mem_filter, mem_powerset, mem_univ, true_and] at hΨ ⊢
          refine ⟨fun x hx => ?_, hΨ⟩
          obtain ⟨y, -, rfl⟩ := mem_map.1 hx
          exact y.property
        · intro A hA
          simp only [mem_filter, mem_powerset] at hA
          exact Finset.subtype_map_of_mem fun x hx => hA.1 hx
        · intro Ψ _
          ext x
          simp [Finset.mem_subtype]
        · intro A hA
          simp only [mem_filter, mem_powerset] at hA
          have hmap : (A.subtype (· ∈ U)).map (Function.Embedding.subtype _) = A :=
            Finset.subtype_map_of_mem fun x hx => hA.1 hx
          unfold faultWeight
          congr 1
          · conv_lhs => rw [← hmap]
            rw [prod_map]
            rfl
          · have hc : ((A.subtype (· ∈ U))ᶜ).map (Function.Embedding.subtype _) = U \ A := by
              ext x
              simp only [mem_map, mem_compl, Finset.mem_subtype, Function.Embedding.coe_subtype,
                mem_sdiff]
              constructor
              · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
              · rintro ⟨hxU, hxA⟩; exact ⟨⟨x, hxU⟩, hxA, rfl⟩
            rw [← hc, prod_map]
            rfl
