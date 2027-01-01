/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.RecordedRectangleReduction

/-! # Regressions for branchwise ownership with overlapping search regions -/

open Finset
open FTQCLean

private def retained (report flag : Bool) : Finset (Fin 4) :=
  match report, flag with
  | false, false => {0, 1}
  | false, true => {2, 3}
  | true, false => {1, 2}
  | true, true => {0, 3}

private def region (flag : Bool) : Finset (Fin 4) :=
  if flag then {0, 2, 3} else {0, 1, 2}

private def mark (F : Finset (Fin 4)) (report : Bool) : Finset Bool :=
  univ.filter fun i => 2 ≤ #(F ∩ retained report i)

private theorem retained_subset_region (report i : Bool) :
    retained report i ⊆ region i := by
  cases report <;> cases i <;> decide

private theorem retained_disjoint (report i j : Bool) (hne : i ≠ j) :
    Disjoint (retained report i) (retained report j) := by
  cases report <;> cases i <;> cases j <;> first | contradiction | decide

private theorem region_size (i : Bool) : (region i).card = 3 := by
  cases i <;> decide

-- The same physical set can mark different coarse locations under
-- different records. In particular a map on the fault marginal alone
-- cannot specify the actual coarse law.
example : mark ({0, 1} : Finset (Fin 4)) false = {false} ∧
    mark ({0, 1} : Finset (Fin 4)) true = ∅ := by decide

-- The enumerator's regions overlap, so a theorem requiring disjoint
-- fixed search regions does not apply.
example : ¬ Disjoint (region false) (region true) := by decide

private theorem reduced_noise (a : FaultRecordLaw (Fin 4) Bool) {p : ℝ} (hp : 0 ≤ p)
    (hRate : ∀ l, a.rates l ≤ p) :
    IsLocalStochastic (fun S => ∑ o, a.pushJoint mark S o) (fun _ => 3 * p ^ 2) := by
  have h := a.pushJoint_localStochastic_of_owned mark (fun _ => retained) (fun _ => region)
    (fun _ => 2) (fun _ => 3) (fun _ => p)
    (fun F o _ i hi => (mem_filter.mp (show i ∈ mark F o from hi)).2)
    (fun _ o _ i _ j _ hne => retained_disjoint o i j hne)
    (fun _ _ o _ _ i _ => retained_subset_region o i)
    (fun _ i _ => (region_size i).le)
    (fun _ _ _ l _ => hRate l)
    (fun _ => hp)
  simpa only [show (Nat.choose 3 2 : ℝ) = 3 by norm_num] using h

-- A common physical law suppresses the joint inclusion event at fourth
-- order even though the two static search regions intersect.
example (a : FaultRecordLaw (Fin 4) Bool) {p : ℝ} (hp : 0 ≤ p)
    (hRate : ∀ l, a.rates l ≤ p) :
    a.jointEventMass (fun F o => (univ : Finset Bool) ⊆ mark F o) ≤ 9 * p ^ 4 := by
  rw [← a.sum_superset_pushJoint mark univ]
  have h := (reduced_noise a hp hRate).sum_superset_le univ
  apply h.trans_eq
  rw [prod_const]
  change (3 * p ^ 2) ^ 2 = 9 * p ^ 4
  ring

-- Counting distinct feasible unions sharpens the estimate to fourth
-- order with unit coefficient: every compatible pair of two-site
-- witnesses must occupy the same entire four-site universe.
example (a : FaultRecordLaw (Fin 4) Bool) {p : ℝ} (hRate : ∀ l, a.rates l = p) :
    a.jointEventMass (fun F o => (univ : Finset Bool) ⊆ mark F o) ≤ p ^ 4 := by
  let T : Finset Bool := univ
  let W (i : Bool) := (region i).powersetCard 2
  have he : a.jointEventMass (fun F o => T ⊆ mark F o) ≤
      a.budget (FaultRecordLaw.disjointUnions T W) := by
    apply a.jointEventMass_le_disjointUnionBudget _ T W
    intro F o _ hT
    exact FaultRecordLaw.exists_ownedWitness (retained o) region (fun _ => 2)
      (fun i _ => retained_subset_region o i)
      (fun i hi => (mem_filter.mp (hT hi)).2)
      (fun i _ j _ hne => retained_disjoint o i j hne)
  have hc : FaultRecordLaw.disjointUnions T W ⊆ (univ : Finset (Fin 4)).powersetCard 4 := by
    intro U hU
    have hu := FaultRecordLaw.disjointUnions_subset_powersetCard T region (fun _ => 2) hU
    have ht : (∑ _i ∈ T, (2 : ℕ)) = 4 := by decide
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hu).2.trans ht⟩
  have hb : a.budget (FaultRecordLaw.disjointUnions T W) ≤
      a.budget ((univ : Finset (Fin 4)).powersetCard 4) :=
    sum_le_sum_of_subset_of_nonneg hc fun _ _ _ =>
      prod_nonneg fun l _ => a.stochastic.rate_nonneg l
  have hf := a.budget_powersetCard_le (univ : Finset (Fin 4)) 4 (fun l _ => (hRate l).le)
  exact he.trans (hb.trans (by simpa only [card_univ, Fintype.card_fin, Nat.choose_self,
    Nat.cast_one, one_mul] using hf))

-- Two coarse marks cannot both charge the same two physical sites.
example : FaultRecordLaw.disjointUnions (univ : Finset Bool)
    (fun _ => (univ : Finset (Fin 2)).powersetCard 2) = ∅ := by
  apply subset_empty.mp
  intro U hU
  have hu := FaultRecordLaw.disjointUnions_subset_powersetCard (univ : Finset Bool)
    (fun _ => (univ : Finset (Fin 2))) (fun _ => 2) hU
  have hcard : (∑ _i : Bool, (2 : ℕ)) = 4 := by decide
  have hfour := (mem_powersetCard.mp hu).2.trans hcard
  have htwo : U.card ≤ 2 := by
    simpa only [Fintype.card_fin] using U.card_le_univ
  omega
