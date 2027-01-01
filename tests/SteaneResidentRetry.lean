/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.RetryLayout

/-! # Adversarial retry records on the original physical fault law

A single physical lower verification CNOT can reject either outer attempt.
A correlated history placing that fault in both slots exhausts with its
entire input mass. A successful first report skips a broken backup. -/

open Finset Matrix ConcatThreshold Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.PauliHistory Steane713.Ancilla.Preparation
open Steane713.Ancilla.Preparation.Nested Steane713.Ancilla.Preparation.Outer
open Steane713.Ancilla.Preparation.Outer.Retry

namespace ResidentRetryRegression

private def pulse : Preparation.Seed where
  history := { value := fun t b => if t = .check 2 ∧ b = true then (Pi.single 2 1,0) else 0 }
  finish := 1

private def address : Outer.Address := .lower true 0 (.inl (.check (.gate 2)))

private def attempt (broken : Bool) : Outer.History where
  lower b j := if broken = true ∧ b = true ∧ j = 0 then pulse else clean
  encoder := fun _ _ _ _ => 1
  check := fun _ _ _ => 1
  last := fun _ _ _ => 1

private def charge (b : Bool) : Finset Outer.Address := if b then {address} else ∅

theorem lower_reports (b : Bool) :
    historyFlags (attempt b) = ⟨true,!b,true⟩ := by cases b <;> decide +kernel

private theorem accepted (b : Bool) : (historyFlags (attempt b)).ok = !b := by
  rw [lower_reports]
  cases b <;> rfl

private theorem factory_charge (b : Bool) : Outer.Confined (attempt b) (charge b) := by
  constructor
  · intro v j s hs
    by_cases hit : b = true ∧ v = true ∧ j = 0
    · obtain ⟨rfl,rfl,rfl⟩ := hit
      change s ∈ pulse.path at hs
      have eq : pulse.path = {.inl (.check (.gate 2))} := by decide +kernel
      rw [eq,mem_singleton] at hs
      simp [hs,charge,address]
    · have empty : clean.path = ∅ := by decide +kernel
      simp [attempt,hit,empty] at hs
  · intro _ _ _ _ nz
    exact (nz rfl).elim
  · intro _ _ _ nz
    exact (nz rfl).elim
  · intro _ _ _ nz
    exact (nz rfl).elim

private def ec : FactoryHistory.Six := fun _ _ => ⟨0,0,0⟩

private theorem ec_clear (p a) : (ec p a).charged = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s
  change ¬ s ∈ (FactoryHistory.HalfHistory.mk (fun _ => 0) 0 0).charged
  rw [FactoryHistory.factory_only_charges]
  have emp : (0 : FactoryHistory.History).charged = ∅ := by decide +kernel
  simp [emp]

private def history (b c : Bool) : Retry.History :=
  ⟨attempt b,attempt c,fun _ _ _ => 1,fun _ => ec⟩

private def path (b c : Bool) : Finset Retry.Site :=
  (charge (b && c)).disjSum ((charge b).disjSum ∅)

theorem original_paths (b c : Bool) : Retry.Confined (history b c) (path b c) := by
  constructor
  · change path b c ⊆ executed (historyFlags (attempt b)).ok
    rw [accepted]
    cases b <;> simp [path,charge,executed,disjSum_subset]
  · simpa only [firstSet,path,toRight_disjSum,toLeft_disjSum,history] using factory_charge b
  · intro yes
    change (historyFlags (attempt b)).ok = true at yes
    rw [accepted,Bool.not_eq_true'] at yes
    subst b
    constructor
    · simpa only [path,toRight_disjSum,toLeft_disjSum,primary,history] using factory_charge false
    · intro _ _ _ nz
      exact (nz rfl).elim
    · intro j p a k hk
      change k ∈ (ec p a).charged at hk
      simp [ec_clear] at hk
  · intro no
    change (historyFlags (attempt b)).ok = false at no
    rw [accepted,Bool.not_eq_false'] at no
    subst b
    constructor
    · simpa only [backupSet,path,toLeft_disjSum,Bool.true_and,backup,history] using factory_charge c
    · intro k
      exact k.elim0
    · intro j p a k hk
      change k ∈ (ec p a).charged at hk
      simp [ec_clear] at hk

theorem three_routes : selected (history false true) = .first ∧ path false true = ∅ ∧
    selected (history true false) = .second ∧ path true false = {first address} ∧
    selected (history true true) = .exhausted ∧
    path true true = {first address,second address} := by
  have pair : path true true = {first address,second address} := by
    ext (x|x) <;> simp [path,charge,first,second,Resident.prep]
  rw [pair]
  simp [selected,decision,history,accepted,path,charge,first,second,Resident.prep]

theorem backup_delivery (a : Axis) : Resident.leafSupport
    (residual (history true false) a .second) = ∅ := by
  have h := delivered_leaves (original_paths true false)
    (by simp [three_routes.2.2.2.1]) a
  rw [three_routes.2.2.1] at h
  have none : (path true false).toRight.toRight.toRight = ∅ := rfl
  apply subset_empty.mp
  simpa only [Resident.ecLeaves,none,image_empty] using h

private def late : Retry.History := { history false true with park := fun k j i =>
    if k = 30 ∧ j = 2 ∧ i = 4 then (Pauli.Z ()) else 1 }

private def lateSite := parked 30 2 4

theorem last_idle_owned : Retry.Confined late {lateSite} := by
  have ok : (historyFlags late.first).ok = true := accepted false
  constructor
  · simp only [ok,executed,ite_true]
    exact singleton_subset_iff.mpr (inr_mem_disjSum.mpr (mem_univ _))
  · have clear : firstSet {lateSite} = ∅ := rfl
    rw [clear]
    exact factory_charge false
  · intro _
    constructor
    · have clear : ({lateSite} : Finset Retry.Site).toRight.toLeft = ∅ := rfl
      rw [clear]
      exact factory_charge false
    · intro k j i nz
      change (if k = 30 ∧ j = 2 ∧ i = 4 then (Pauli.Z ()) else 1) ≠ 1 at nz
      split at nz
      · obtain ⟨rfl,rfl,rfl⟩ := ‹_ ∧ _ ∧ _›
        simp [lateSite,parked]
      · exact (nz rfl).elim
    · intro j p a k hk
      change k ∈ (ec p a).charged at hk
      simp [ec_clear] at hk
  · simp [ok]

theorem last_idle_corrected (a : Axis) :
    Resident.leafSupport (residual late a .first) = ∅ := by
  have out := delivered_leaves last_idle_owned (by simp) a
  have hit : selected late = .first := three_routes.1
  have clear : ({lateSite} : Finset Retry.Site).toRight.toRight.toRight = ∅ := rfl
  apply subset_empty.mp
  simpa only [hit,Resident.ecLeaves,clear,image_empty] using out

private noncomputable def weight (q : ℝ) (b : Bool) := if b then q^2 else 1-q^2

private def charged (b : Bool) := path b b

/-- The two failures are perfectly correlated. Every required subset still
obeys the local-stochastic bound for any rate in the unit interval. -/
theorem correlated_law {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsLocalStochastic (fun Φ => ∑ b with charged b = Φ, weight q b) (fun _ => q) := by
  classical
  have cleanPath : charged false = ∅ := rfl
  have doublePath : charged true = {first address,second address} := three_routes.2.2.2.2.2
  have size : (charged true).card = 2 := by rw [doublePath]; simp [first,second]
  constructor
  · intro Φ
    apply sum_nonneg
    intro b _
    cases b
    · change 0 ≤ 1 - q^2
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hq')]
    · exact sq_nonneg q
  · rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
    simp [weight]
  · intro T
    rw [sum_fiberwise_eq_sum_filter,sum_filter,Fintype.sum_bool,prod_const]
    simp only [mem_filter,mem_univ,true_and,cleanPath,subset_empty,weight,ite_true,
      Bool.false_eq_true,ite_false]
    by_cases emp : T = ∅
    · simp [emp]
    · have pos := card_pos.mpr (nonempty_of_ne_empty emp)
      by_cases inside : T ⊆ charged true
      · have cap := (card_le_card inside).trans_eq size
        have small : T.card = 1 ∨ T.card = 2 := by omega
        rcases small with one | two
        · simp [emp,inside,one]
          nlinarith [mul_nonneg hq (sub_nonneg.mpr hq')]
        · simp [emp,inside,two]
      · simp [emp,inside,pow_nonneg hq]

theorem exhaustion_mass (a : Axis) (s : OldPair) (d : OldPair → ℂ) (q : ℝ) :
    (∑ b : Bool, weight q b * recorded (history b b) a s d
      (fun v => if v = .exhausted then 1 else 0)) = q^2 * vecNormSq d := by
  simp [recorded_law,selected,decision,history,accepted,weight]

end ResidentRetryRegression
