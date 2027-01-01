/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.Containment
import FTQCLean.FT.Gadget.ThresholdTheorem

/-! # Unconditional events under the original physical history law

Lower rejection can occur after one fault. With accepted lower inputs,
outer rejection or a residual beyond the fixed Hamming recovery needs two
distinct physical addresses. Both bounds use the same joint seed weights. -/

open Finset ConcatThreshold Steane713.Syndrome Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

def lowerInternal (s : Address) : Bool := match s with
  | .lower _ _ (.inl _) => true
  | _ => false

def internal : Finset Address := univ.filter fun s => lowerInternal s = true

set_option maxRecDepth 100000 in
theorem internal_count : internal.card = 3374 := by decide +kernel

theorem rejected_hit (h : History) {Φ : Finset Address} (ins : Confined h Φ)
    (bad : ¬ LowerOK h) : (Φ ∩ internal).Nonempty := by
  unfold LowerOK at bad
  push Not at bad
  obtain ⟨b,j,no⟩ := bad
  have live : (h.lower b j).history.charged.Nonempty := by
    by_contra! emp
    rw [FactoryHistory.eq_zero_of_empty emp,FactoryHistory.clean_frames.2] at no
    exact no (by decide +kernel)
  obtain ⟨k,hk⟩ := live
  exact ⟨.lower b j (.inl k),mem_inter.mpr ⟨ins.lower b j _ (inl_mem_disjSum.mpr hk),
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩

/-- Failure of the sufficient exact output certificate or rejection at the outer check. -/
def OuterBad (h : History) (a : Axis) : Prop := (historyFlags h).check ≠ true ∨
  ∃ j, (normal (outputFrame h a j)).val ≠ Pauli.scalar (outputFrame h a j).phase

theorem bad_needs_two (h : History) (a : Axis) {Φ : Finset Address} (ins : Confined h Φ)
    (bad : OuterBad h a) : 2 ≤ (affected h Φ).card := by
  by_contra! small
  obtain ⟨ok,correct⟩ := good_result h a ins (by omega)
  rcases bad with no | ⟨j,no⟩
  · exact no ok
  · exact no (correct j)

variable {I : Type*} [Fintype I]

private theorem physical_bound (path : I → Finset Address) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {p : Address → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (bound : ∀ s, p s ≤ q)
    (ev : I → Prop) [DecidablePred ev] (R : Finset Address) (A t : ℕ) (size : R.card ≤ A)
    (hit : ∀ i, ev i → t + 1 ≤ (path i ∩ R).card) :
    ∑ i with ev i, w i ≤ A.choose (t + 1) * q^(t + 1) := by
  have h := exRec_t_bound (A := A) (t := t) law R size (fun l _ => bound l)
    ((law.rate_nonneg (.check 0 0)).trans (bound _))
  rw [sum_fiberwise_eq_sum_filter] at h
  apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)) h
  intro i hi
  simpa only [mem_filter,mem_univ,true_and] using
    And.intro (mem_univ (path i)) (hit i (mem_filter.mp hi).2)

open Classical in
theorem failure_bounds (h : I → History) (a : Axis) (path : I → Finset Address) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ins : ∀ i, Confined (h i) (path i)) {p : Address → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (bound : ∀ s, p s ≤ q) :
    (∑ i with ¬ LowerOK (h i), w i) ≤ 3374*q ∧
    (∑ i with LowerOK (h i) ∧ OuterBad (h i) a, w i) ≤ 9568125*q^2 := by
  constructor
  · have est := physical_bound path w hw law bound (fun i => ¬ LowerOK (h i)) internal 3374 0
      internal_count.le (fun i no => card_pos.mpr (rejected_hit _ (ins i) no))
    simpa using est
  · have est := physical_bound path w hw law bound (fun i => LowerOK (h i) ∧ OuterBad (h i) a)
      univ 4375 1 (by rw [card_univ,counts.1]) (fun i ⟨ok,bad⟩ => by
        rw [inter_univ]
        by_contra! few
        have n := bad_needs_two _ _ (ins i) bad
        have l := affected_one _ (ins i) (by omega) ok
        omega)
    norm_num [Nat.choose_two_right] at est
    exact est

end Steane713.Ancilla.Preparation.Outer
