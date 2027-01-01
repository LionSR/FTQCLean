/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.RetryLayout

/-! # Two-attempt release under the original local-stochastic law

Exhaustion has one physical witness in each factory slot. Released excess
residual has a pair on the executing route. The event bounds weight complete
raw records by the original joint seed law. -/

open Finset ConcatThreshold Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

set_option maxRecDepth 4096

namespace Steane713.Ancilla.Preparation.Outer.Retry

private def across : Outer.Address × Outer.Address ↪ Finset Site where
  toFun p := {first p.1,second p.2}
  inj' := by
    intro p q eq
    have same (s : Site) := Finset.ext_iff.mp eq s
    apply Prod.ext
    · simpa [first,second,Resident.prep] using (same (first p.1)).mp (by simp)
    · simpa [first,second,Resident.prep] using (same (second p.2)).mp (by simp)

def exhaustionPairs : BadFamily Site := univ.map across

theorem exhaustion_count : exhaustionPairs.card = 19140625 := by
  simp only [exhaustionPairs,card_map,card_univ,Fintype.card_prod,Outer.counts.1]

private theorem pair_member (p : Outer.Address × Outer.Address) : across p ∈ exhaustionPairs :=
  by
    unfold exhaustionPairs
    simp only [mem_map,mem_univ,true_and]
    exact ⟨p,rfl⟩

attribute [local irreducible] exhaustionPairs

private theorem exhaustion_size {T : Finset Site} (h : T ∈ exhaustionPairs) : T.card = 2 := by
  unfold exhaustionPairs at h
  rw [mem_map] at h
  obtain ⟨p,_,rfl⟩ := h
  change ({first p.1,second p.2} : Finset Site).card = 2
  simp [first,second]

private theorem exhaustion_event {h : History} {Φ : Finset Site} (ins : Confined h Φ)
    (ex : selected h = .exhausted) : ¬ exhaustionPairs.Avoiding Φ := by
  obtain ⟨x,y,hx,hy⟩ := exhausted_witness ins ex
  apply (BadFamily.not_avoiding_iff _ _).mpr
  refine ⟨across (x,y),?_,?_⟩
  · exact pair_member (x,y)
  · change insert (first x) {second y} ⊆ Φ
    exact insert_subset hx (singleton_subset_iff.mpr hy)

attribute [local irreducible] selected tooMany historyFlags recorded

open Classical in
theorem seed_bounds {I : Type*} [Fintype I] (h : I → History) (a : Axis)
    (path : I → Finset Site) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ins : ∀ i, Confined (h i) (path i)) {p : Site → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (le : ∀ s, p s ≤ q) :
    (∑ i with selected (h i) = .exhausted, w i) ≤ 19140625 * q^2 ∧
    (∑ i with tooMany (h i) a (selected (h i)), w i) ≤ ((39333 : ℕ).choose 2 : ℕ) * q^2 := by
  constructor
  · have est := (BadFamily.prob_not_avoiding_le law exhaustionPairs).trans
      (BadFamily.enumerator_mono exhaustionPairs law.rate_nonneg le)
    rw [sum_fiberwise_eq_sum_filter] at est
    have size : exhaustionPairs.enumerator (fun _ => q) = 19140625 * q^2 := by
      unfold BadFamily.enumerator
      simp only [prod_const]
      have each (T : Finset Site) (ht : T ∈ exhaustionPairs) :=
        congrArg (q ^ ·) (exhaustion_size ht)
      rw [sum_congr rfl each,sum_const,exhaustion_count]
      simp
    rw [size] at est
    apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)) est
    intro i hi
    simpa only [mem_filter,mem_univ,true_and] using
      And.intro (mem_univ (path i)) (exhaustion_event (ins i) (mem_filter.mp hi).2)
  · have est := exRec_t_bound (A := 39333) (t := 1) law univ
        (by rw [card_univ,counts.1]) (fun s _ => le s)
        ((law.rate_nonneg (first (.check 0 0))).trans (le _))
    rw [sum_fiberwise_eq_sum_filter] at est
    apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)) est
    intro i hi
    simpa only [mem_filter,mem_univ,true_and,inter_univ] using
      And.intro (mem_univ (path i)) (residual_needs_pair (a := a) (ins i) (mem_filter.mp hi).2)

open Classical in
theorem recorded_bounds {I : Type*} [Fintype I] (h : I → History) (a : Axis) (s : OldPair)
    (d : OldPair → ℂ) (path : I → Finset Site) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ins : ∀ i, Confined (h i) (path i)) {p : Site → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (le : ∀ s, p s ≤ q) :
    (∑ i, w i * recorded (h i) a s d (fun v => if v = .exhausted then 1 else 0)) ≤
      vecNormSq d * (19140625 * q^2) ∧
    (∑ i, w i * recorded (h i) a s d (fun v => if tooMany (h i) a v then 1 else 0)) ≤
      vecNormSq d * (((39333 : ℕ).choose 2 : ℕ) * q^2) := by
  obtain ⟨ex,bad⟩ := seed_bounds h a path w hw ins law le
  have event (ev : I → Prop) [DecidablePred ev] (c : ℝ) (cap : ∑ i with ev i, w i ≤ c) :
      (∑ i, w i * (vecNormSq d * (if ev i then 1 else 0))) ≤ vecNormSq d * c := by
    have nonneg : 0 ≤ vecNormSq d := sum_nonneg fun _ _ => Complex.normSq_nonneg _
    simpa [sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_comm (vecNormSq d)] using
      mul_le_mul_of_nonneg_left cap nonneg
  simp only [recorded_law]
  exact ⟨event _ _ ex,event _ _ bad⟩

end Steane713.Ancilla.Preparation.Outer.Retry
