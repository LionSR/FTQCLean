/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CorrelatedFactory

/-!
# Coarse-graining a correlated physical fault law

Coarse faults are events of one shared record, which may contain the genuine
outcomes of several factories. A positive-mass branch that fails a region's
certificate contains a witness in that region. Disjoint physical regions
then give a local-stochastic law on the induced set of coarse failures.
Neither the record events nor the physical faults need to be independent.
-/

open Finset

namespace FTQCLean.FaultRecordLaw

variable {Loc Ω K : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
variable (a : FaultRecordLaw Loc Ω)

theorem eventMass_mono {E G : Ω → Prop} (h : ∀ o, E o → G o) :
    a.eventMass E ≤ a.eventMass G := by
  classical
  exact sum_le_sum fun F _ => sum_le_sum_of_subset_of_nonneg
    (fun o ho => mem_filter.mpr ⟨mem_univ _, h o (mem_filter.mp ho).2⟩)
    (fun o _ _ => a.joint_nonneg F o)

theorem eventMass_le_budget (W : Finset (Finset Loc)) (E : Ω → Prop)
    (h : ∀ F o, 0 < a.joint F o → E o → ∃ S ∈ W, S ⊆ F) :
    a.eventMass E ≤ a.budget W := by
  classical
  let P := fun F => ∃ o, 0 < a.joint F o ∧ E o
  exact (a.eventMass_le_mass_of_support E P (fun F o ho he => ⟨o, ho, he⟩)).trans
    (a.stochastic.sum_le_sum_of_exists_subset P W (fun F ⟨o, ho, he⟩ => h F o ho he))

/-- Push the joint law through the outcome-dependent coarse fault set. -/
noncomputable def coarseWeight (mark : Ω → Finset K) (S : Finset K) : ℝ :=
  a.eventMass fun o => mark o = S

theorem coarseWeight_nonneg (mark : Ω → Finset K) (S : Finset K) :
    0 ≤ a.coarseWeight mark S := by
  classical
  exact sum_nonneg fun F _ => sum_nonneg fun o _ => a.joint_nonneg F o

variable [Fintype K]

/-- Exact push-forward on arbitrary coarse events, including containment
of a specified subset of output locations. -/
theorem sum_coarseWeight_filter (mark : Ω → Finset K) (P : Finset K → Prop)
    [DecidablePred P] :
    (∑ S with P S, a.coarseWeight mark S) = a.eventMass (fun o => P (mark o)) := by
  classical
  simp only [coarseWeight, eventMass]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext o
  simp

variable [DecidableEq K]

/-- A disjoint regional certificate yields the full inclusion inequalities,
not just separate upper bounds on the marginal failure rates. -/
theorem coarseWeight_localStochastic (mark : Ω → Finset K)
    (region : K → Finset Loc) (W : K → Finset (Finset Loc))
    (hsep : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hfit : ∀ i S, S ∈ W i → S ⊆ region i)
    (hw : ∀ F o, 0 < a.joint F o → ∀ i ∈ mark o, ∃ S ∈ W i, S ⊆ F) :
    IsLocalStochastic (a.coarseWeight mark) (fun i => a.budget (W i)) where
  nonneg := a.coarseWeight_nonneg mark
  sum_eq_one := by
    have hh := a.sum_coarseWeight_filter mark (fun _ => True)
    simpa [eventMass] using hh.trans (by simpa [eventMass] using a.stochastic.sum_eq_one)
  sum_superset_le T := by
    rw [a.sum_coarseWeight_filter]
    exact a.eventMass_le_product T region W (fun i _ j _ => hsep i j)
      (fun i _ => hfit i) _ (fun F o ho hT i hi => hw F o ho i (hT hi))

/-- The fault set of a collection of local operations can be certified by
a minimum number of faults inside each operation's physical region. -/
theorem coarseWeight_of_minimum_faults (mark : Ω → Finset K)
    (region : K → Finset Loc) (d : K → ℕ)
    (hsep : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hcount : ∀ F o, 0 < a.joint F o → ∀ i ∈ mark o, d i ≤ #(F ∩ region i)) :
    IsLocalStochastic (a.coarseWeight mark)
      (fun i => a.budget ((region i).powersetCard (d i))) := by
  apply a.coarseWeight_localStochastic mark region _ hsep
  · intro i S hS
    exact (mem_powersetCard.mp hS).1
  · intro F o ho i hi
    obtain ⟨S, hsub, hc⟩ := exists_subset_card_eq (hcount F o ho i hi)
    exact ⟨S, mem_powersetCard.mpr ⟨hsub.trans inter_subset_right, hc⟩,
      hsub.trans inter_subset_left⟩

/-- Uniform physical rate bounds within each region imply the usual weighted
binomial coarse rates. Regions may have different sizes and tolerances. -/
theorem coarseWeight_of_minimum_faults_uniform (mark : Ω → Finset K)
    (region : K → Finset Loc) (d : K → ℕ) (p : K → ℝ)
    (hsep : ∀ i j, i ≠ j → Disjoint (region i) (region j))
    (hcount : ∀ F o, 0 < a.joint F o → ∀ i ∈ mark o, d i ≤ #(F ∩ region i))
    (hp : ∀ i l, l ∈ region i → a.rates l ≤ p i) :
    IsLocalStochastic (a.coarseWeight mark)
      (fun i => (#(region i)).choose (d i) * p i ^ d i) := by
  apply (a.coarseWeight_of_minimum_faults mark region d hsep hcount).mono
  intro i
  calc a.budget ((region i).powersetCard (d i))
      ≤ ∑ _S ∈ (region i).powersetCard (d i), p i ^ d i := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hSR, hcard⟩ := mem_powersetCard.mp hS
        change (∏ l ∈ S, a.rates l) ≤ _
        rw [← hcard, ← prod_const]
        exact prod_le_prod₀ (fun l _ => a.stochastic.rate_nonneg l) (fun l hl => hp i l (hSR hl))
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- At one operation, exact behavior on every branch with zero or one
regional fault rules out failure unless the physical fault set contains a
distinct pair. The pair weights are nonuniform and do not require
independence. -/
theorem eventMass_le_distinctPairBudget (E : Ω → Prop) (region : Finset Loc)
    (hgood : ∀ F o, 0 < a.joint F o → #(F ∩ region) ≤ 1 → ¬ E o) :
    a.eventMass E ≤ a.budget (region.powersetCard 2) := by
  apply a.eventMass_le_budget
  intro F o ho he
  have hn : 2 ≤ #(F ∩ region) := by
    by_contra ht
    exact hgood F o ho (by omega) he
  obtain ⟨S, hsub, hc⟩ := exists_subset_card_eq hn
  exact ⟨S, mem_powersetCard.mpr ⟨hsub.trans inter_subset_right, hc⟩,
    hsub.trans inter_subset_left⟩

end FTQCLean.FaultRecordLaw

namespace FTQCLean.OrderedFactoryWitnesses

variable {Loc Ω J K : Type*} [Fintype Loc] [DecidableEq Loc]
variable [Fintype Ω] [Fintype J] [LinearOrder J]
variable (a : FaultRecordLaw Loc Ω)
variable (c : OrderedFactoryWitnesses Loc Ω J)

/-- A finite family of unions, selecting one physical witness at each
charged attempt. Taking an image may identify different selections. -/
noncomputable def combinedWitness (T : Finset J) (W : J → Finset (Finset Loc)) :
    Finset (Finset Loc) := by
  classical
  exact (T.pi W).image fun f => T.attach.biUnion fun i => f i.val i.property

omit [Fintype Loc] [Fintype J] in
private theorem combinedWitness_mem_of_choices (T : Finset J) (W : J → Finset (Finset Loc))
    (F : Finset Loc) (h : ∀ i ∈ T, ∃ S ∈ W i, S ⊆ F) :
    ∃ S ∈ combinedWitness T W, S ⊆ F := by
  classical
  choose g hg using h
  refine ⟨T.attach.biUnion (fun i => g i.val i.property), ?_, ?_⟩
  · exact mem_image.mpr ⟨g, mem_pi.mpr fun i hi => (hg i hi).1, rfl⟩
  · intro l hl
    obtain ⟨i, _, hli⟩ := mem_biUnion.mp hl
    exact (hg i.val i.property).2 hli

omit [Fintype Loc] [Fintype Ω] in
private theorem combinedWitness_subset {T : Finset J} {W : J → Finset (Finset Loc)}
    (hfit : ∀ i ∈ T, ∀ S ∈ W i, S ⊆ c.slots i)
    {S : Finset Loc} (hS : S ∈ combinedWitness T W) : S ⊆ univ.biUnion c.slots := by
  classical
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hS
  intro l hl
  obtain ⟨i, _, hli⟩ := mem_biUnion.mp hl
  exact mem_biUnion.mpr
    ⟨i.val, mem_univ _, hfit i.val i.property _ (mem_pi.mp hf i.val i.property) hli⟩

omit [Fintype J] in
private theorem combinedWitness_budget_le (T : Finset J) (W : J → Finset (Finset Loc))
    (hfit : ∀ i ∈ T, ∀ S ∈ W i, S ⊆ c.slots i) :
    a.budget (combinedWitness T W) ≤ ∏ i ∈ T, a.budget (W i) := by
  classical
  simp only [combinedWitness, FaultRecordLaw.budget]
  rw [prod_sum]
  refine (sum_image_le_sum_of_nonneg _ _ (fun S => ∏ l ∈ S, a.rates l)
    (fun S => prod_nonneg fun l _ => a.stochastic.rate_nonneg l)).trans_eq ?_
  apply sum_congr rfl
  intro f hf
  rw [prod_biUnion]
  intro i _ j _ hij
  exact (c.separate i.val j.val (fun h => hij (Subtype.ext h))).mono
    (hfit i.val i.property _ (mem_pi.mp hf i.val i.property))
    (hfit j.val j.property _ (mem_pi.mp hf j.val j.property))

private def prefixWith (i : J) : Finset J := insert i (univ.filter (· < i))

private def chosenFamilies (i : J) : J → Finset (Finset Loc) :=
  fun j => if j = i then c.badWitness j else c.rejectWitness j

/-- All physical locations charged to this capped ordered bank. -/
def region : Finset Loc := univ.biUnion c.slots

/-- The regional witness family has one exhaustion alternative and one
alternative for each position of the first accepted bad output. -/
noncomputable def failureWitness : Finset (Finset Loc) :=
  combinedWitness univ c.rejectWitness ∪
    univ.biUnion (fun i => combinedWitness (prefixWith i) (c.chosenFamilies i))

omit [Fintype Loc] [Fintype Ω] in
theorem failureWitness_fits {S : Finset Loc} (hS : S ∈ c.failureWitness) : S ⊆ c.region := by
  classical
  rcases mem_union.mp hS with h | h
  · exact c.combinedWitness_subset (fun j _ => c.rejectFits j) h
  · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    apply c.combinedWitness_subset _ hi
    intro j _ V hV
    by_cases hj : j = i
    · exact c.badFits j V (by simpa [chosenFamilies, hj] using hV)
    · exact c.rejectFits j V (by simpa [chosenFamilies, hj] using hV)

theorem failureWitness_complete (h : c.Certifies a) (F : Finset Loc) (o : Ω)
    (hpos : 0 < a.joint F o) (hf : c.Fails o) :
    ∃ S ∈ c.failureWitness, S ⊆ F := by
  classical
  rcases hf with he | ⟨i, hi⟩
  · obtain ⟨S, hS, hsub⟩ := combinedWitness_mem_of_choices univ c.rejectWitness F
      (fun j _ => h.rejected j F o hpos (he j))
    exact ⟨S, mem_union_left _ hS, hsub⟩
  · obtain ⟨S, hS, hsub⟩ := combinedWitness_mem_of_choices (prefixWith i) (c.chosenFamilies i) F
      (by
        intro j hj
        by_cases he : j = i
        · subst j
          simpa [chosenFamilies] using h.acceptedBad i F o hpos hi.2.1 hi.2.2
        · have hb := (mem_filter.mp ((mem_insert.mp hj).resolve_left he)).2
          simpa [chosenFamilies, he] using h.rejected j F o hpos (hi.1 j hb))
    exact ⟨S, mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hS⟩), hsub⟩

/-- Bound the witness family itself, so the estimate can be composed
across banks without multiplying merely marginal probability bounds. -/
theorem failureWitness_budget_le :
    a.budget c.failureWitness ≤
      (∏ j, a.budget (c.rejectWitness j)) +
        ∑ i, a.budget (c.badWitness i) *
          ∏ j ∈ (univ.filter (· < i)), a.budget (c.rejectWitness j) := by
  classical
  have hn (S : Finset Loc) : 0 ≤ ∏ l ∈ S, a.rates l :=
    prod_nonneg fun l _ => a.stochastic.rate_nonneg l
  have hb (i : J) : a.budget (combinedWitness (prefixWith i) (c.chosenFamilies i)) ≤
      a.budget (c.badWitness i) *
        ∏ j ∈ (univ.filter (· < i)), a.budget (c.rejectWitness j) := by
    refine (c.combinedWitness_budget_le a _ _ ?_).trans_eq ?_
    · intro j _ V hV
      by_cases hj : j = i
      · exact c.badFits j V (by simpa [chosenFamilies, hj] using hV)
      · exact c.rejectFits j V (by simpa [chosenFamilies, hj] using hV)
    · rw [prefixWith, prod_insert (by simp)]
      simp only [chosenFamilies]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [ite_eq_right (ne_of_lt (mem_filter.mp hj).2)]
  calc a.budget c.failureWitness ≤ a.budget (combinedWitness univ c.rejectWitness) +
      a.budget (univ.biUnion (fun i => combinedWitness (prefixWith i) (c.chosenFamilies i))) := by
        unfold FaultRecordLaw.budget failureWitness
        calc _ ≤ _ + ∑ S ∈ combinedWitness univ c.rejectWitness ∩
              univ.biUnion (fun i => combinedWitness (prefixWith i) (c.chosenFamilies i)),
                ∏ l ∈ S, a.rates l :=
              le_add_of_nonneg_right (sum_nonneg fun S _ => hn S)
          _ = _ := sum_union_inter
    _ ≤ _ := add_le_add (c.combinedWitness_budget_le a _ _ (fun j _ => c.rejectFits j))
      ((sum_biUnion_le_sum_of_nonneg _ _ _ hn).trans (sum_le_sum fun i _ => hb i))

variable [Fintype K] [DecidableEq K]

/-- Joint coarse failure law for disjoint ordered banks reading a common
record. Each bank may use its own reject and bad-accept predicates. -/
theorem coarseWeight_banks (banks : K → OrderedFactoryWitnesses Loc Ω J)
    (mark : Ω → Finset K)
    (hmark : ∀ o i, i ∈ mark o → (banks i).Fails o)
    (hsep : ∀ i j, i ≠ j → Disjoint (banks i).region (banks j).region)
    (hc : ∀ i, (banks i).Certifies a) :
    IsLocalStochastic (a.coarseWeight mark) (fun i =>
      (∏ j, a.budget ((banks i).rejectWitness j)) +
        ∑ k, a.budget ((banks i).badWitness k) *
          ∏ j ∈ (univ.filter (· < k)), a.budget ((banks i).rejectWitness j)) := by
  exact (a.coarseWeight_localStochastic mark (fun i => (banks i).region)
    (fun i => (banks i).failureWitness) hsep
    (fun i _ hS => (banks i).failureWitness_fits hS)
    (fun F o ho i hi => (banks i).failureWitness_complete a (hc i) F o ho
      (hmark o i hi))).mono (fun i => (banks i).failureWitness_budget_le a)

end FTQCLean.OrderedFactoryWitnesses
