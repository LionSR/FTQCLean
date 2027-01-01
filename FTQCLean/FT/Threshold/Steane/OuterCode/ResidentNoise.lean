/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentBudget

/-! # Original physical pair witnesses for the released EC output

Exceeding one residual data leaf on an accepted port requires two distinct
addresses in the joint factory, waiting and EC history. The complete record
mass is summed before weighting the original seeds. -/

open Finset ConcatThreshold Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

def exceeds {n} (h : History n) (a : Axis) :=
  1 < (leafSupport (outgoing h.ec (incoming h a))).card

theorem pair_needed {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (ok : (historyFlags h.factory).ok = true) {a : Axis} (bad : exceeds h a) : 2 ≤ Φ.card := by
  by_contra! few
  have one : Φ.card ≤ 1 := by omega
  have lower : LowerOK h.factory := (lower_flag _).mp (Bool.and_eq_true_iff.mp ok).1
  have out := (card_le_card (residual_leaves ins one lower a)).trans ((leaves_card h Φ).trans one)
  exact (not_lt_of_ge out) bad

theorem pair_witness {n} {h : History n} {Φ : Finset (Site n)} (ins : Confined h Φ)
    (ok : (historyFlags h.factory).ok = true) {a : Axis} (bad : exceeds h a) :
    ∃ T ⊆ Φ, T.card = 2 := exists_subset_card_eq (pair_needed ins ok bad)

noncomputable def releasedBadMass {n} (h : History n) (a : Axis) (g : Gates h a)
    (d : Old × Old → ℂ) : ℝ := by
  classical
  exact ∑ x : Old × Old, ∑ s : LowerRecords, ∑ m, ∑ t : Readings,
    vecNormSq (consume h a g ⟨(recordEquiv h.factory).symm (x,s),m,t⟩ d) *
      (if (flags (select s) m).ok = true ∧ exceeds h a then 1 else 0)

open Classical in
theorem mass_eq {n} (h : History n) (a : Axis) (g : Gates h a) (d : Old × Old → ℂ) :
    releasedBadMass h a g d =
      vecNormSq d * (if (historyFlags h.factory).ok = true ∧ exceeds h a then 1 else 0) :=
  recorded_law h a g d (fun f => if f.ok = true ∧ exceeds h a then 1 else 0)

open Classical in
theorem recorded_rate {I : Type*} [Fintype I] {n} (h : I → History n) (a : Axis)
    (g : ∀ i, Gates (h i) a) (path : I → Finset (Site n)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ins : ∀ i, Confined (h i) (path i)) {p : Site n → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (le : ∀ s, p s ≤ q)
    (d : Old × Old → ℂ) : (∑ i, w i * releasedBadMass (h i) a (g i) d) ≤
      vecNormSq d * ((33439+49*n).choose 2 * q^2) := by
  let ev (i : I) := (historyFlags (h i).factory).ok = true ∧ exceeds (h i) a
  have q0 := (law.rate_nonneg (prep (.check 0 0))).trans (le _)
  have est := exRec_t_bound (A := 33439+49*n) (t := 1) law univ
    (by rw [card_univ,counts]) (fun s _ => le s) q0
  rw [sum_fiberwise_eq_sum_filter] at est
  have bound : ∑ i with ev i, w i ≤ (33439+49*n).choose 2 * q^2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)) est
    intro i hi
    obtain ⟨ok,bad⟩ := (mem_filter.mp hi).2
    simpa only [mem_filter,mem_univ,true_and,inter_univ] using pair_needed (ins i) ok bad
  have mass0 : 0 ≤ vecNormSq d := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  simpa [mass_eq,ev,sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_comm (vecNormSq d)] using
    mul_le_mul_of_nonneg_left bound mass0

end Steane713.Ancilla.Preparation.Outer.Resident
