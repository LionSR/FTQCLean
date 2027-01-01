/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# Ordered factory selection with correlated faults

A single local-stochastic law applies to the whole finite bank of attempts,
not to laws conditioned on earlier verifier reports. Each rejected attempt
and each accepted-but-unusable output needs a physical witness in its own
slot. Disjointness of slots gives a joint bound even if readout records,
faults and discarded workspace are correlated.
-/

open Finset

namespace FTQCLean

/-- The fault-pattern marginal of a classical joint law with arbitrary records
is local stochastic. A record need not be a function of the fault pattern. -/
structure FaultRecordLaw (Loc Ω : Type*) [Fintype Loc] [DecidableEq Loc] [Fintype Ω] where
  joint : Finset Loc → Ω → ℝ
  rates : Loc → ℝ
  joint_nonneg : ∀ F o, 0 ≤ joint F o
  stochastic : IsLocalStochastic (fun F => ∑ o, joint F o) rates

namespace FaultRecordLaw

variable {Loc Ω : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
variable (a : FaultRecordLaw Loc Ω)

/-- Mass of a predicate on the original fault-pattern/record pair. -/
noncomputable def jointEventMass (E : Finset Loc → Ω → Prop) : ℝ := by
  classical
  exact ∑ F : Finset Loc, ∑ o with E F o, a.joint F o

/-- Probability of a record event after forgetting the physical fault set. -/
noncomputable def eventMass (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ F : Finset Loc, ∑ o with E o, a.joint F o

theorem eventMass_le_mass_of_support (E : Ω → Prop) (P : Finset Loc → Prop)
    [DecidablePred P] (h : ∀ F o, 0 < a.joint F o → E o → P F) :
    a.eventMass E ≤ ∑ F with P F, ∑ o, a.joint F o := by
  classical
  rw [eventMass, sum_filter]
  apply sum_le_sum
  intro F _
  by_cases hF : P F
  · rw [ite_eq_left hF]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun o _ _ => a.joint_nonneg F o
  · rw [ite_eq_right hF]
    apply sum_nonpos
    intro o ho
    exact le_of_not_gt fun hpos => hF (h F o hpos (mem_filter.mp ho).2)

theorem eventMass_union_le (E G : Ω → Prop) :
    a.eventMass (fun o => E o ∨ G o) ≤ a.eventMass E + a.eventMass G := by
  classical
  simp only [eventMass, ← sum_add_distrib]
  apply sum_le_sum
  intro F _
  have h : (univ.filter fun o => E o ∨ G o) =
      (univ.filter E) ∪ (univ.filter G) := by
    ext o
    simp
  rw [h]
  calc ∑ o ∈ univ.filter E ∪ univ.filter G, a.joint F o
      ≤ (∑ o ∈ univ.filter E ∪ univ.filter G, a.joint F o) +
          ∑ o ∈ univ.filter E ∩ univ.filter G, a.joint F o :=
        le_add_of_nonneg_right (sum_nonneg fun o _ => a.joint_nonneg F o)
    _ = _ := sum_union_inter

theorem eventMass_biUnion_le {K : Type*} (T : Finset K) (E : K → Ω → Prop) :
    a.eventMass (fun o => ∃ j ∈ T, E j o) ≤ ∑ j ∈ T, a.eventMass (E j) := by
  classical
  simp only [eventMass]
  calc ∑ F : Finset Loc, ∑ o with ∃ j ∈ T, E j o, a.joint F o
      ≤ ∑ F : Finset Loc, ∑ j ∈ T, ∑ o with E j o, a.joint F o :=
        sum_le_sum fun F _ => sum_filter_exists_le T E _ (a.joint_nonneg F)
    _ = _ := sum_comm

/-- Sum of physical witness weights within a slot. -/
def budget (W : Finset (Finset Loc)) : ℝ :=
  ∑ S ∈ W, ∏ l ∈ S, a.rates l

theorem budget_nonneg (W : Finset (Finset Loc)) : 0 ≤ a.budget W :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => a.stochastic.rate_nonneg l

/-- Lift the disjoint-fault-witness product bound to events on actual
records. A witness is needed only for a pair of positive joint mass. -/
theorem eventMass_le_product {K : Type*} (T : Finset K)
    (slots : K → Finset Loc) (W : K → Finset (Finset Loc))
    (hslots : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (slots i) (slots j))
    (hfit : ∀ i ∈ T, ∀ S ∈ W i, S ⊆ slots i) (E : Ω → Prop)
    (hw : ∀ F o, 0 < a.joint F o → E o → ∀ i ∈ T, ∃ S ∈ W i, S ⊆ F) :
    a.eventMass E ≤ ∏ i ∈ T, a.budget (W i) := by
  classical
  let possible := fun F => ∃ o, 0 < a.joint F o ∧ E o
  refine (a.eventMass_le_mass_of_support E possible (fun F o h eo => ⟨o, h, eo⟩)).trans ?_
  refine a.stochastic.sum_le_prod_of_disjoint_witness T W possible ?_
  rintro F ⟨o, ho, he⟩
  choose g hg using hw F o ho he
  let witnesses : K → Finset Loc := fun i => if hi : i ∈ T then g i hi else ∅
  have hw' (i : K) (hi : i ∈ T) : witnesses i ∈ W i ∧ witnesses i ⊆ F := by
    simpa [witnesses, hi] using hg i hi
  refine ⟨witnesses, hw', ?_⟩
  intro i hi j hj hij
  exact (hslots i hi j hj hij).mono (hfit i hi _ (hw' i hi).1) (hfit j hj _ (hw' j hj).1)

end FaultRecordLaw

/-- A fixed finite bank of ordered attempts with physical witnesses in
disjoint slots. The common record carries the outcomes jointly. -/
structure OrderedFactoryWitnesses (Loc Ω K : Type*) [DecidableEq Loc] where
  slots : K → Finset Loc
  separate : ∀ i j, i ≠ j → Disjoint (slots i) (slots j)
  reject : K → Ω → Prop
  bad : K → Ω → Prop
  rejectWitness : K → Finset (Finset Loc)
  badWitness : K → Finset (Finset Loc)
  rejectFits : ∀ i S, S ∈ rejectWitness i → S ⊆ slots i
  badFits : ∀ i S, S ∈ badWitness i → S ⊆ slots i

namespace OrderedFactoryWitnesses

variable {Loc Ω K : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] [Fintype K] [LinearOrder K]
variable (c : OrderedFactoryWitnesses Loc Ω K)

private def earlier (i : K) : Finset K := univ.filter (· < i)

/-- The input record causes attempt `i` to be examined. -/
def Reaches (i : K) (o : Ω) : Prop := ∀ j < i, c.reject j o

/-- Returning a bad output requires it to be accepted and all earlier
attempts rejected. Outcomes of later attempts are unrestricted. -/
def FirstBadAt (i : K) (o : Ω) : Prop := c.Reaches i o ∧ ¬c.reject i o ∧ c.bad i o

/-- The bank fails by exhaustion or by delivering the first accepted bad output. -/
def Fails (o : Ω) : Prop := (∀ i, c.reject i o) ∨ ∃ i, c.FirstBadAt i o

/-- A rejection-positive branch has a witness in the slot even when we
condition on nothing. Bad witnesses are only needed on acceptance. -/
structure Certifies (a : FaultRecordLaw Loc Ω) : Prop where
  rejected : ∀ i F o, 0 < a.joint F o → c.reject i o → ∃ S ∈ c.rejectWitness i, S ⊆ F
  acceptedBad : ∀ i F o, 0 < a.joint F o →
    ¬c.reject i o → c.bad i o → ∃ S ∈ c.badWitness i, S ⊆ F

variable {c} {a : FaultRecordLaw Loc Ω}

theorem reach_mass_le (h : c.Certifies a) (i : K) :
    a.eventMass (c.Reaches i) ≤ ∏ j ∈ earlier i, a.budget (c.rejectWitness j) :=
  a.eventMass_le_product (earlier i) c.slots c.rejectWitness
    (fun j _ k _ => c.separate j k) (fun j _ => c.rejectFits j) _ <| by
      intro F o hp hr j hj
      exact h.rejected j F o hp (hr j (mem_filter.mp hj).2)

omit [LinearOrder K] in
theorem exhausted_mass_le (h : c.Certifies a) :
    a.eventMass (fun o => ∀ j, c.reject j o) ≤ ∏ j, a.budget (c.rejectWitness j) :=
  a.eventMass_le_product univ c.slots c.rejectWitness
    (fun j _ k _ => c.separate j k) (fun j _ => c.rejectFits j) _ <| by
      intro F o hp hr j _
      exact h.rejected j F o hp (hr j)

/-- Each failure term charges the earlier rejected slots and the selected
bad-accepted slot against the *same* global fault law. -/
theorem firstBadAt_mass_le (h : c.Certifies a) (i : K) :
    a.eventMass (c.FirstBadAt i) ≤
      a.budget (c.badWitness i) * ∏ j ∈ earlier i, a.budget (c.rejectWitness j) := by
  classical
  let W := fun j => if j = i then c.badWitness j else c.rejectWitness j
  have hf (j : K) (_ : j ∈ insert i (earlier i)) (S : Finset Loc) (hS : S ∈ W j) :
      S ⊆ c.slots j := by
    by_cases hj : j = i
    · exact c.badFits j S (by simpa [W, hj] using hS)
    · exact c.rejectFits j S (by simpa [W, hj] using hS)
  have hh := a.eventMass_le_product (insert i (earlier i)) c.slots W
    (fun j _ k _ => c.separate j k) hf (c.FirstBadAt i) (by
      intro F o hp ho j hj
      by_cases he : j = i
      · subst j
        simpa [W] using h.acceptedBad i F o hp ho.2.1 ho.2.2
      · have hb := (mem_filter.mp ((mem_insert.mp hj).resolve_left he)).2
        simpa [W, he] using h.rejected j F o hp (ho.1 j hb))
  refine hh.trans_eq ?_
  rw [prod_insert (by simp [earlier])]
  simp only [W, ite_eq_left rfl]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (ne_of_lt (mem_filter.mp hj).2)]

/-- Nonuniform capped-branch failure bound from global local-stochastic
noise and disjoint location witnesses. No conditional bounds are used. -/
theorem failure_mass_le (h : c.Certifies a) :
    a.eventMass c.Fails ≤
      (∏ j, a.budget (c.rejectWitness j)) +
        ∑ i, a.budget (c.badWitness i) * ∏ j ∈ earlier i, a.budget (c.rejectWitness j) := by
  classical
  apply (a.eventMass_union_le _ _).trans
  apply add_le_add (exhausted_mass_le h)
  have hu := a.eventMass_biUnion_le univ c.FirstBadAt
  have hb : a.eventMass (fun o => ∃ i, c.FirstBadAt i o) ≤
      ∑ i, a.eventMass (c.FirstBadAt i) := by
    simpa using hu
  exact hb.trans (sum_le_sum fun i _ => firstBadAt_mass_le h i)

/-- If inspecting attempt `i` costs `cost i` only when reached, its marginal
reach bound gives the corresponding expected sequential inspection cost. -/
theorem work_le (h : c.Certifies a) (cost : K → ℝ) (hc : ∀ i, 0 ≤ cost i) :
    ∑ i, a.eventMass (c.Reaches i) * cost i ≤
      ∑ i, (∏ j ∈ earlier i, a.budget (c.rejectWitness j)) * cost i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (reach_mass_le h i) (hc i)

section Uniform

variable {n : ℕ} {bank : OrderedFactoryWitnesses Loc Ω (Fin n)}

private theorem earlier_budget_le_pow {q : ℝ} (h : ∀ i, a.budget (bank.rejectWitness i) ≤ q)
    (i : Fin n) : (∏ j ∈ earlier i, a.budget (bank.rejectWitness j)) ≤ q ^ i.val := by
  refine (prod_le_prod₀ (fun j _ => a.budget_nonneg (bank.rejectWitness j))
    (fun j _ => h j)).trans_eq ?_
  rw [prod_const]
  congr 1
  change #{j : Fin n | j.val < i.val} = i.val
  rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le]

/-- Joint witnesses recover the geometric capped failure bound even when
conditioning on rejection would change the physical fault rates. -/
theorem failure_mass_le_geometric (h : bank.Certifies a) {q b : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1) (hb : 0 ≤ b)
    (hr : ∀ i, a.budget (bank.rejectWitness i) ≤ q)
    (hbad : ∀ i, a.budget (bank.badWitness i) ≤ b) :
    a.eventMass bank.Fails ≤ q ^ n + b / (1 - q) := by
  refine (failure_mass_le h).trans (add_le_add ?_ ?_)
  · calc (∏ j, a.budget (bank.rejectWitness j)) ≤ ∏ _j : Fin n, q :=
          prod_le_prod₀ (fun j _ => a.budget_nonneg (bank.rejectWitness j)) (fun j _ => hr j)
      _ = q ^ n := by simp
  · calc (∑ i, a.budget (bank.badWitness i) *
        ∏ j ∈ earlier i, a.budget (bank.rejectWitness j))
        ≤ ∑ i : Fin n, q ^ i.val * b := by
          apply sum_le_sum
          intro i _
          rw [mul_comm (q ^ i.val)]
          exact mul_le_mul (hbad i) (earlier_budget_le_pow hr i)
            (prod_nonneg fun j _ => a.budget_nonneg (bank.rejectWitness j)) hb
      _ = ∑ i ∈ range n, q ^ i * b := Fin.sum_univ_eq_sum_range (fun i => q ^ i * b) n
      _ ≤ b / (1 - q) := sum_range_pow_mul_le hb hq0 hq n

/-- Only conditional inspection consumes the stated expected cost. If the
attempts were prepared in parallel, their full preparation cost must be
charged independently of this bound. -/
theorem work_le_geometric (h : bank.Certifies a) {q C : ℝ}
    (hq0 : 0 ≤ q) (hq : q < 1) (hC : 0 ≤ C)
    (hr : ∀ i, a.budget (bank.rejectWitness i) ≤ q)
    (cost : Fin n → ℝ) (hc : ∀ i, cost i ≤ C) :
    (∑ i, a.eventMass (bank.Reaches i) * cost i) ≤ C / (1 - q) := by
  have hm (i : Fin n) : 0 ≤ a.eventMass (bank.Reaches i) := by
    classical
    exact sum_nonneg fun F _ => sum_nonneg fun o _ => a.joint_nonneg F o
  calc (∑ i, a.eventMass (bank.Reaches i) * cost i) ≤ ∑ i : Fin n, q ^ i.val * C := by
        apply sum_le_sum
        intro i _
        exact (mul_le_mul_of_nonneg_left (hc i) (hm i)).trans
          (mul_le_mul_of_nonneg_right ((reach_mass_le h i).trans
            (earlier_budget_le_pow hr i)) hC)
    _ = ∑ i ∈ range n, q ^ i * C := Fin.sum_univ_eq_sum_range (fun i => q ^ i * C) n
    _ ≤ C / (1 - q) := sum_range_pow_mul_le hC hq0 hq n

end Uniform

end OrderedFactoryWitnesses
end FTQCLean
