/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CorrelatedFactoryReduction

/-!
# Record-preserving contraction of overlapping fault regions

A rectangle classifier can use the physical fault pattern and its actual
record jointly. Counting only pairwise disjoint witnesses on that same
branch permits overlapping search regions. A joint inclusion query can
use a smaller search region than a single-location marginal does.
-/

open Finset

namespace FTQCLean.FaultRecordLaw

variable {Loc Ω K : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
variable (a : FaultRecordLaw Loc Ω)

/-- Mass of a predicate on the original fault-pattern/record pair. -/
noncomputable def jointEventMass (E : Finset Loc → Ω → Prop) : ℝ := by
  classical
  exact ∑ F : Finset Loc, ∑ o with E F o, a.joint F o

/-- An event can only use physical fault patterns supporting a positive-mass
branch of that event. This is not a conditional probability bound. -/
theorem jointEventMass_le_marginal (E : Finset Loc → Ω → Prop)
    (P : Finset Loc → Prop) [DecidablePred P]
    (h : ∀ F o, 0 < a.joint F o → E F o → P F) :
    a.jointEventMass E ≤ ∑ F with P F, ∑ o, a.joint F o := by
  classical
  rw [jointEventMass, sum_filter]
  apply sum_le_sum
  intro F _
  by_cases hF : P F
  · rw [ite_eq_left hF]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun o _ _ => a.joint_nonneg F o
  · rw [ite_eq_right hF]
    exact sum_nonpos fun o ho => le_of_not_gt fun hp => hF (h F o hp (mem_filter.mp ho).2)

/-- The search families can overlap, but one common branch must supply a
disjoint tuple simultaneously. Multiplying separate event marginals
does not give this bound. -/
theorem jointEventMass_le_witness_product (E : Finset Loc → Ω → Prop)
    (T : Finset K) (W : K → Finset (Finset Loc))
    (h : ∀ F o, 0 < a.joint F o → E F o →
      ∃ g : K → Finset Loc,
        (∀ i ∈ T, g i ∈ W i ∧ g i ⊆ F) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j)) :
    a.jointEventMass E ≤ ∏ i ∈ T, a.budget (W i) := by
  classical
  let P := fun F => ∃ o, 0 < a.joint F o ∧ E F o
  refine (a.jointEventMass_le_marginal E P (fun F o hp he => ⟨o, hp, he⟩)).trans ?_
  exact a.stochastic.sum_le_prod_of_disjoint_witness T W P
    (fun F ⟨o, hp, he⟩ => h F o hp he)

/-- The distinct physical unions represented by pairwise disjoint
witness tuples. Overlapping static search regions can yield both
infeasible tuples and multiple tuples with the same physical union. -/
noncomputable def disjointUnions (T : Finset K) (W : K → Finset (Finset Loc)) :
    Finset (Finset Loc) := by
  classical
  exact ((T.pi W).filter fun f => ∀ i j : {i // i ∈ T}, i ≠ j →
    Disjoint (f i.val i.property) (f j.val j.property)).image fun f =>
      T.attach.biUnion fun i => f i.val i.property

omit [Fintype Loc] in
theorem biUnion_mem_disjointUnions (T : Finset K) (W : K → Finset (Finset Loc))
    (g : K → Finset Loc) (hg : ∀ i ∈ T, g i ∈ W i)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j)) :
    T.biUnion g ∈ disjointUnions T W := by
  classical
  unfold disjointUnions
  refine mem_image.mpr ⟨fun i _ => g i, mem_filter.mpr ⟨mem_pi.mpr hg, ?_⟩, ?_⟩
  · intro i j h
    exact hdisj i.val i.property j.val j.property (fun e => h (Subtype.ext e))
  · ext l
    simp

/-- If the joint event has a compatible tuple, count the union once,
rather than adding independent copies of overlapping coordinates. -/
theorem jointEventMass_le_disjointUnionBudget (E : Finset Loc → Ω → Prop)
    (T : Finset K) (W : K → Finset (Finset Loc))
    (h : ∀ F o, 0 < a.joint F o → E F o →
      ∃ g : K → Finset Loc,
        (∀ i ∈ T, g i ∈ W i ∧ g i ⊆ F) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j)) :
    a.jointEventMass E ≤ a.budget (disjointUnions T W) := by
  classical
  let P := fun F => ∃ o, 0 < a.joint F o ∧ E F o
  refine (a.jointEventMass_le_marginal E P (fun F o hp he => ⟨o, hp, he⟩)).trans ?_
  apply a.stochastic.sum_le_sum_of_exists_subset P (disjointUnions T W)
  rintro F ⟨o, hp, he⟩
  obtain ⟨g, hg, hd⟩ := h F o hp he
  refine ⟨T.biUnion g, biUnion_mem_disjointUnions T W g (fun i hi => (hg i hi).1) hd, ?_⟩
  rw [biUnion_subset]
  exact fun i hi => (hg i hi).2

/-- Summing over distinct feasible unions is at least as sharp as
multiplying the separate enumerators before identifying equal unions. -/
theorem disjointUnionBudget_le_product (T : Finset K) (W : K → Finset (Finset Loc)) :
    a.budget (disjointUnions T W) ≤ ∏ i ∈ T, a.budget (W i) := by
  classical
  simp only [disjointUnions, budget, prod_sum]
  let good := fun f : (i : K) → i ∈ T → Finset Loc => ∀ i j : {i // i ∈ T}, i ≠ j →
    Disjoint (f i.val i.property) (f j.val j.property)
  calc _
      ≤ ∑ f ∈ (T.pi W).filter good,
          ∏ l ∈ T.attach.biUnion (fun i => f i.val i.property), a.rates l :=
        sum_image_le_sum_of_nonneg _ _ (fun S : Finset Loc => ∏ l ∈ S, a.rates l)
          (fun S => prod_nonneg fun l _ =>
          a.stochastic.rate_nonneg l)
    _ = ∑ f ∈ (T.pi W).filter good, ∏ i ∈ T.attach, ∏ l ∈ f i.val i.property, a.rates l := by
      apply sum_congr rfl
      intro f hf
      rw [prod_biUnion]
      exact fun i _ j _ hne => (mem_filter.mp hf).2 i j hne
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ =>
      prod_nonneg fun i _ => prod_nonneg fun l _ => a.stochastic.rate_nonneg l

omit [Fintype Loc] in
/-- Each possible union of disjoint witnesses consists of exactly the sum
of their sizes, all inside the original finite search footprint. -/
theorem disjointUnions_subset_powersetCard (T : Finset K) (search : K → Finset Loc)
    (d : K → ℕ) :
    disjointUnions T (fun i => (search i).powersetCard (d i)) ⊆
      (T.biUnion search).powersetCard (∑ i ∈ T, d i) := by
  classical
  intro U hU
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hU
  obtain ⟨hFit, hSep⟩ := mem_filter.mp hf
  have hm (i : {i // i ∈ T}) :
      f i.val i.property ⊆ search i.val ∧ #(f i.val i.property) = d i.val :=
    mem_powersetCard.mp (mem_pi.mp hFit i.val i.property)
  refine mem_powersetCard.mpr ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨i.val, i.property, (hm i).1 hi⟩
  · rw [card_biUnion (fun i _ j _ hne => hSep i j hne)]
    calc
      _ = ∑ i ∈ T.attach, d i.val := sum_congr rfl fun i _ => (hm i).2
      _ = _ := sum_attach _ _

variable [DecidableEq K]

/-- Joint law after changing the fault labels and retaining the original
record. The predicate of being a bad rectangle may depend on both. -/
noncomputable def pushJoint (mark : Finset Loc → Ω → Finset K) (S : Finset K) (o : Ω) : ℝ :=
  ∑ F with mark F o = S, a.joint F o

theorem pushJoint_nonneg (mark : Finset Loc → Ω → Finset K) (S : Finset K) (o : Ω) :
    0 ≤ a.pushJoint mark S o :=
  sum_nonneg fun F _ => a.joint_nonneg F o

/-- Every positive-mass coarse pair lifts to an actual physical pair with
the same record. In particular subsequent stages do not resample it. -/
theorem pushJoint_pos_iff (mark : Finset Loc → Ω → Finset K) (S : Finset K) (o : Ω) :
    0 < a.pushJoint mark S o ↔ ∃ F, mark F o = S ∧ 0 < a.joint F o := by
  unfold pushJoint
  rw [sum_pos_iff_of_nonneg (fun F _ => a.joint_nonneg F o)]
  simp

variable [Fintype K]

/-- Exact change of variables, for any predicate of the coarse pattern
and retained record, at fixed record. -/
theorem sum_filter_pushJoint (mark : Finset Loc → Ω → Finset K) (o : Ω)
    (P : Finset K → Prop) [DecidablePred P] :
    (∑ S with P S, a.pushJoint mark S o) = ∑ F with P (mark F o), a.joint F o := by
  unfold pushJoint
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext F
  simp

private theorem sum_pushJoint (mark : Finset Loc → Ω → Finset K) (o : Ω) :
    (∑ S, a.pushJoint mark S o) = ∑ F, a.joint F o := by
  apply sum_fiberwise

/-- The probability of a set of requested flags remains a joint event
on the original pair. It is not a product of the flag marginals. -/
theorem sum_superset_pushJoint (mark : Finset Loc → Ω → Finset K) (T : Finset K) :
    (∑ S with T ⊆ S, ∑ o, a.pushJoint mark S o) =
      a.jointEventMass (fun F o => T ⊆ mark F o) := by
  classical
  rw [sum_comm]
  simp_rw [a.sum_filter_pushJoint]
  unfold jointEventMass
  simp only [sum_filter]
  rw [sum_comm]

/-- A witness guarantee for every joint query yields a stochastic
marginal on the marked locations, with the original record retained. -/
theorem pushJoint_localStochastic (mark : Finset Loc → Ω → Finset K)
    (W : Finset K → K → Finset (Finset Loc)) (q : K → ℝ)
    (hWitness : ∀ T F o, 0 < a.joint F o → T ⊆ mark F o →
      ∃ g : K → Finset Loc,
        (∀ i ∈ T, g i ∈ W T i ∧ g i ⊆ F) ∧
        ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j))
    (hBudget : ∀ T i, i ∈ T → a.budget (W T i) ≤ q i) :
    IsLocalStochastic (fun S => ∑ o, a.pushJoint mark S o) q where
  nonneg S := sum_nonneg fun o _ => a.pushJoint_nonneg mark S o
  sum_eq_one := by
    rw [sum_comm]
    simp only [sum_pushJoint]
    rw [sum_comm]
    exact a.stochastic.sum_eq_one
  sum_superset_le T := by
    rw [a.sum_superset_pushJoint mark T]
    exact (a.jointEventMass_le_witness_product _ T (W T) (hWitness T)).trans
      (prod_le_prod₀ (fun i _ => a.budget_nonneg (W T i)) (hBudget T))

omit [Fintype Loc] [Fintype K] [DecidableEq K] in
/-- Turn an actual ownership assignment into a jointly disjoint tuple of
malignant subsets. A query may prune the search region, but may not
replace the ownership assignment by a different branch's assignment. -/
theorem exists_ownedWitness {T : Finset K} {F : Finset Loc}
    (keep search : K → Finset Loc) (d : K → ℕ)
    (hFit : ∀ i ∈ T, keep i ⊆ search i)
    (hCount : ∀ i ∈ T, d i ≤ #(F ∩ keep i))
    (hSep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (keep i) (keep j)) :
    ∃ g : K → Finset Loc,
      (∀ i ∈ T, g i ∈ (search i).powersetCard (d i) ∧ g i ⊆ F) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j) := by
  classical
  have hex (i : K) (hi : i ∈ T) := exists_subset_card_eq (hCount i hi)
  choose g hg using hex
  let G (i : K) : Finset Loc := if hi : i ∈ T then g i hi else ∅
  have hG (i : K) (hi : i ∈ T) := hg i hi
  refine ⟨G, ?_, ?_⟩
  · intro i hi
    have hs : G i ⊆ F ∩ keep i ∧ #(G i) = d i := by
      simpa only [G, dite_eq_left hi] using hG i hi
    exact ⟨mem_powersetCard.mpr ⟨hs.1.trans (inter_subset_right.trans (hFit i hi)), hs.2⟩,
      hs.1.trans inter_subset_left⟩
  · intro i hi j hj hij
    have hi' : G i ⊆ F ∩ keep i := by
      simpa only [G, dite_eq_left hi] using (hG i hi).1
    have hj' : G j ⊆ F ∩ keep j := by
      simpa only [G, dite_eq_left hj] using (hG j hj).1
    exact (hSep i hi j hj hij).mono (hi'.trans inter_subset_right) (hj'.trans inter_subset_right)

/-- A binomial search budget counts physical subsets of the declared size,
with a nonuniform rate bound allowed separately for each rectangle. -/
theorem budget_powersetCard_le (region : Finset Loc) (d : ℕ) {p : ℝ}
    (hr : ∀ l ∈ region, a.rates l ≤ p) :
    a.budget (region.powersetCard d) ≤ (region.card.choose d : ℝ) * p ^ d := by
  calc a.budget (region.powersetCard d)
      ≤ ∑ _S ∈ region.powersetCard d, p ^ d := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
        change (∏ l ∈ S, a.rates l) ≤ _
        rw [← hc, ← prod_const]
        exact prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) (fun l hl => hr l (hs hl))
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- At each positive branch the truncated rectangles own disjoint
retained regions. Each marked rectangle counts only faults in its
owned region; the enumerator is allowed to search a larger region
that depends on the specified joint query. -/
theorem pushJoint_localStochastic_of_owned (mark : Finset Loc → Ω → Finset K)
    (keep : Finset Loc → Ω → K → Finset Loc) (search : Finset K → K → Finset Loc)
    (d cap : K → ℕ) (p : K → ℝ)
    (hCount : ∀ F o, 0 < a.joint F o → ∀ i ∈ mark F o, d i ≤ #(F ∩ keep F o i))
    (hSep : ∀ F o, 0 < a.joint F o →
      ∀ i ∈ mark F o, ∀ j ∈ mark F o, i ≠ j → Disjoint (keep F o i) (keep F o j))
    (hFit : ∀ T F o, 0 < a.joint F o → T ⊆ mark F o →
      ∀ i ∈ T, keep F o i ⊆ search T i)
    (hCap : ∀ T i, i ∈ T → (search T i).card ≤ cap i)
    (hRate : ∀ T i, i ∈ T → ∀ l ∈ search T i, a.rates l ≤ p i)
    (hNonneg : ∀ i, 0 ≤ p i) :
    IsLocalStochastic (fun S => ∑ o, a.pushJoint mark S o)
      (fun i => (Nat.choose (cap i) (d i) : ℝ) * p i ^ d i) := by
  apply a.pushJoint_localStochastic mark (fun T i => (search T i).powersetCard (d i))
  · intro T F o hp hT
    exact exists_ownedWitness (keep F o) (search T) d (hFit T F o hp hT)
      (fun i hi => hCount F o hp i (hT hi)) (fun i hi j hj => hSep F o hp i (hT hi) j (hT hj))
  · intro T i hi
    apply (a.budget_powersetCard_le _ _ (hRate T i hi)).trans
    have hc : (search T i).card.choose (d i) ≤ (cap i).choose (d i) :=
      Nat.choose_le_choose (d i) (hCap T i hi)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (hNonneg i) _)

/-- A coarse joint law accepts a separately proved stochastic bound
for its fault marginal. No information about the record is discarded. -/
noncomputable def pushLaw (mark : Finset Loc → Ω → Finset K) (q : K → ℝ)
    (h : IsLocalStochastic (fun S => ∑ o, a.pushJoint mark S o) q) :
    FaultRecordLaw K Ω where
  joint := a.pushJoint mark
  rates := q
  joint_nonneg := a.pushJoint_nonneg mark
  stochastic := h

/-- Pushing and then selecting an event is exactly selecting the
preimage event under the original joint law. -/
theorem pushLaw_jointEventMass (mark : Finset Loc → Ω → Finset K) (q : K → ℝ)
    (h : IsLocalStochastic (fun S => ∑ o, a.pushJoint mark S o) q)
    (E : Finset K → Ω → Prop) :
    (a.pushLaw mark q h).jointEventMass E = a.jointEventMass (fun F o => E (mark F o) o) := by
  classical
  simp only [jointEventMass, pushLaw, sum_filter]
  rw [sum_comm]
  symm
  rw [sum_comm]
  symm
  apply sum_congr rfl
  intro o _
  simpa only [sum_filter] using a.sum_filter_pushJoint mark o (fun S => E S o)

/-- Sequential contractions retain one original sample; this equality
does not assume independence between level markers or records. -/
theorem pushJoint_pushLaw {J : Type*} [DecidableEq J]
    (first : Finset Loc → Ω → Finset K) (second : Finset K → Ω → Finset J) (q : K → ℝ)
    (h : IsLocalStochastic (fun S => ∑ o, a.pushJoint first S o) q)
    (U : Finset J) (o : Ω) :
    (a.pushLaw first q h).pushJoint second U o =
      a.pushJoint (fun F ω => second (first F ω) ω) U o :=
  a.sum_filter_pushJoint first o (fun S => second S o = U)

end FTQCLean.FaultRecordLaw
