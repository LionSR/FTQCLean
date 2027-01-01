/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.Independent
import FTQCLean.FT.Noise.TailBounds.SharedEvents
import FTQCLean.ForMathlib.LinearAlgebra.RowNullity

/-!
# Relations in exact erasure classes

Group a family of rows according to the *exact* set of groups they lose.
Within each class, every linear relation among their restrictions to the lost groups
gives a relation on the full loss set. Relations from distinct classes use disjoint sets of
generators. This counts cancellations on arbitrary groups and requires no bound on
the number of checks touching a site.

For each class separately, the mean number of relations is bounded below by a product
model on its rows. This uses supermodularity of nullity and allows rows to share any
number of physical qubits. This construction applies both to the checks themselves and
to their local commutation bits.
-/

open Finset Module Submodule

namespace GroupLoss

/-- A check has a set of flags it touches and a restriction to every loss
set. Restrictions need only depend on the lost flags touched by that row. -/
structure CheckViews (β κ V : Type*) [DecidableEq β] [Zero V] where
  flags : κ → Finset β
  view : Finset β → κ → V
  empty : view ∅ = 0
  inter : ∀ i E, view (flags i ∩ E) i = view E i

namespace CheckViews

variable {β κ V : Type*} [DecidableEq β] [AddCommGroup V] [Module F2 V]
  (P : CheckViews β κ V)

/-- The number of independent relations in one loss class. -/
noncomputable def relations (D : Finset β) (A : Finset κ) : ℝ :=
  rowNullity F2 (P.view D) A

variable [Fintype κ] [Fintype β]

/-- Expected dimension of the relations on the entire random lost set. -/
noncomputable def meanNullity (r : β → ℝ) : ℝ :=
  ∑ E, faultWeight r E * rowNullity F2 (P.view E) univ

omit [Fintype κ] [Fintype β] in
theorem relations_nonneg (D : Finset β) (A : Finset κ) : 0 ≤ P.relations D A :=
  Nat.cast_nonneg _

variable [FiniteDimensional F2 V]

/-- Contributions obtained using disjoint classes add pointwise. -/
theorem sum_relations_le (E : Finset β) :
    ∑ D, P.relations D (univ.filter fun i => P.flags i ∩ E = D) ≤
      (rowNullity F2 (P.view E) univ : ℝ) := by
  let c (i : κ) := P.flags i ∩ E
  have h (D : Finset β) :
      rowNullity F2 (P.view D) (univ.filter fun i => c i = D) =
        rowNullity F2 (P.view E) (univ.filter fun i => c i = D) := by
    apply rowNullity.congr
    intro i hi
    rw [← (mem_filter.1 hi).2]
    exact P.inter i E
  have hsum := rowNullity.sum_fibers_le F2 (P.view E) c
  simp_rw [← h] at hsum
  unfold relations
  exact_mod_cast hsum

variable [DecidableEq κ]

/-- Contribution of a loss class. First lose all groups in `D`. Among checks touching
each group in `D`, retain each independently with its probability of avoiding other losses. -/
noncomputable def classMass (r : β → ℝ) (D : Finset β) : ℝ :=
  (∏ j ∈ D, r j) *
    ∑ V, faultWeight (fun i => ∏ j ∈ P.flags i \ D, (1 - r j)) V *
      P.relations D ((univ.filter fun i => D ⊆ P.flags i) ∩ V)

omit [Fintype β] [FiniteDimensional F2 V] in
theorem classMass_nonneg {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (D : Finset β) : 0 ≤ P.classMass r D := by
  apply mul_nonneg (prod_nonneg fun j _ => hr j)
  apply sum_nonneg
  intro V _
  unfold relations
  exact mul_nonneg (faultWeight_nonneg (fun _ => prod_nonneg fun j _ => sub_nonneg.2 (hr' j))
    (fun _ => prod_le_one₀ (fun j _ => sub_nonneg.2 (hr' j))
      (fun j _ => sub_le_self _ (hr j))) V) (Nat.cast_nonneg _)

/-- **Erasure class bound in expectation.** The independent-row calculation for each
class is a lower bound even when different checks share many of their locations. -/
theorem sum_classMass_le {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    ∑ D, P.classMass r D ≤ P.meanNullity r := by
  have h (D : Finset β) : P.classMass r D ≤
      ∑ E, faultWeight r E * P.relations D
        (univ.filter fun i => P.flags i ∩ E = D) := by
    apply sum_faultWeight_exact_inter_ge (f := P.relations D) _ _ _ hr hr'
      (fun i => P.flags i) D
    · simp [relations]
    · exact fun _ _ h => Nat.cast_le.2 (rowNullity.mono F2 _ h)
    · intro A B
      unfold relations
      exact_mod_cast rowNullity.supermodular F2 (P.view D) A B
  apply (sum_le_sum fun D _ => h D).trans
  rw [sum_comm]
  refine sum_le_sum fun E _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (P.sum_relations_le E)
    (faultWeight_nonneg hr hr' E)

omit [Fintype β] [FiniteDimensional F2 V] in
/-- The empty class gives exactly the expected number of directly surviving rows. -/
theorem classMass_empty (r : β → ℝ) :
    P.classMass r ∅ = ∑ i, ∏ j ∈ P.flags i, (1 - r j) := by
  have h (A : Finset κ) : P.relations ∅ A = A.card := by
    have hz : P.view ∅ = fun _ => 0 := P.empty
    have hbot : span F2 ((fun _ : κ => (0 : V)) '' (A : Set κ)) = ⊥ := by
      refine eq_bot_iff.2 (span_le.2 ?_)
      rintro _ ⟨i, _, rfl⟩
      exact zero_mem _
    rw [relations, rowNullity, hz, hbot, finrank_bot, Nat.sub_zero]
  simp only [classMass, prod_empty, one_mul, sdiff_empty, empty_subset, filter_true,
    univ_inter, h]
  simpa only [sites_id, id] using
    expected_card (id : κ → κ) (fun i => ∏ j ∈ P.flags i, (1 - r j))

end CheckViews

end GroupLoss
