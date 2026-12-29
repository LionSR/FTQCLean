/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss
import FTQCLean.FT.Noise.SharedEvents
import FTQCLean.ForMathlib.LinearAlgebra.RowNullity
import FTQCLean.Stabilizer.BPT.Cleaning

/-!
# Surviving checks from exact erasure classes

Group an independent family of checks according to the *exact* set of groups they lose.
Within each class, every linear relation among their restrictions to the lost groups
gives a surviving stabilizer. Relations from distinct classes use disjoint sets of
generators. This counts cancellations on arbitrary groups and requires no bound on
the number of checks touching a site.

For each class separately, the mean number of relations is bounded below by a product
model on its rows. This uses supermodularity of nullity and allows rows to share any
number of physical qubits.
-/

open Finset Module Submodule

namespace GroupLoss

variable {ι β κ : Type*} [Fintype ι] [DecidableEq β] (b : ι → β)

/-- Loss groups touched by a Pauli vector. -/
def blocks (v : Symp ι F2) : Finset β := (Symp.support v).image b

@[simp] theorem blocks_id (v : Symp ι F2) [DecidableEq ι] :
    blocks id v = Symp.support v := by simp [blocks]

variable [DecidableEq ι]

/-- Restriction of a physical Pauli to the groups in `D`. -/
def project (D : Finset β) : Symp ι F2 →ₗ[F2] Symp ι F2 :=
  Symp.restrict (sites b D : Set ι)

theorem project_inter_blocks (v : Symp ι F2) (E : Finset β) :
    project b (blocks b v ∩ E) v = project b E v := by
  have h (i : ι) (hi : b i ∉ blocks b v) : i ∉ Symp.support v :=
    fun hv => hi (mem_image_of_mem _ hv)
  funext k
  cases k with
  | inl i =>
    by_cases hi : b i ∈ blocks b v
    · simp [project, hi]
    · simp [project, hi, (Symp.notMem_support.1 (h i hi)).1]
  | inr i =>
    by_cases hi : b i ∈ blocks b v
    · simp [project, hi]
    · simp [project, hi, (Symp.notMem_support.1 (h i hi)).2]

variable [Fintype κ] (g : κ → Symp ι F2)

/-- A relation in class `D` is a product of checks that cancels on precisely the groups
it needs to avoid. Count dimensions over the binary field. -/
noncomputable def relations (D : Finset β) (A : Finset κ) : ℝ :=
  rowNullity F2 (project b D ∘ g) A

variable [Fintype β]

/-- **Erasure class bound, pointwise.** All within-class relations count simultaneously. -/
theorem sum_relations_le (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) (E : Finset β) :
    ∑ D, relations b g D (univ.filter fun i => blocks b (g i) ∩ E = D) ≤
      S.stabilizerCount (sites b E)ᶜ := by
  let c (i : κ) := blocks b (g i) ∩ E
  have h (D : Finset β) :
      rowNullity F2 (project b D ∘ g) (univ.filter fun i => c i = D) =
        rowNullity F2 (project b E ∘ g) (univ.filter fun i => c i = D) := by
    apply rowNullity.congr
    intro i hi
    rw [← (mem_filter.1 hi).2]
    exact project_inter_blocks b (g i) E
  have hsum := rowNullity.sum_fibers_le F2 (project b E ∘ g) c
  simp_rw [← h] at hsum
  rw [rowNullity.comp_eq F2 g _ hli] at hsum
  have hs : span F2 (Set.range g) ≤ S.hat := span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hmem i)
  have hp : LinearMap.ker (project b E) ≤
      (Symp.supported ((sites b E)ᶜ : Finset ι) : Submodule F2 (Symp ι F2)) := by
    rw [coe_compl]
    exact fun _ hv => Symp.mem_supported_compl_of_restrict_eq_zero (LinearMap.mem_ker.1 hv)
  have hl := hsum.trans (Submodule.finrank_mono (inf_le_inf hs hp))
  unfold relations StabCode.stabilizerCount
  exact_mod_cast hl

variable [DecidableEq κ]

/-- Contribution of a loss class. First lose all groups in `D`. Among checks touching
each group in `D`, retain each independently with its probability of avoiding other losses. -/
noncomputable def classMass (r : β → ℝ) (D : Finset β) : ℝ :=
  (∏ j ∈ D, r j) *
    ∑ V, faultWeight (fun i => ∏ j ∈ blocks b (g i) \ D, (1 - r j)) V *
      relations b g D ((univ.filter fun i => D ⊆ blocks b (g i)) ∩ V)

omit [Fintype β] in
theorem classMass_nonneg {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (D : Finset β) : 0 ≤ classMass b g r D := by
  apply mul_nonneg (prod_nonneg fun j _ => hr j)
  apply sum_nonneg
  intro V _
  unfold relations
  exact mul_nonneg (faultWeight_nonneg (fun _ => prod_nonneg fun j _ => sub_nonneg.2 (hr' j))
    (fun _ => prod_le_one₀ (fun j _ => sub_nonneg.2 (hr' j))
      (fun j _ => sub_le_self _ (hr j))) V) (Nat.cast_nonneg _)

/-- **Erasure class bound in expectation.** The independent-row calculation for each
class is a lower bound even when different checks share many of their locations. -/
theorem sum_classMass_le (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    ∑ D, classMass b g r D ≤ meanSurviving b S r := by
  have h (D : Finset β) : classMass b g r D ≤
      ∑ E, faultWeight r E * relations b g D
        (univ.filter fun i => blocks b (g i) ∩ E = D) := by
    apply sum_faultWeight_exact_inter_ge (f := relations b g D) _ _ _ hr hr'
      (fun i => blocks b (g i)) D
    · simp [relations]
    · exact fun _ _ h => Nat.cast_le.2 (rowNullity.mono F2 _ h)
    · intro A B
      unfold relations
      exact_mod_cast rowNullity.supermodular F2 (project b D ∘ g) A B
  apply (sum_le_sum fun D _ => h D).trans
  rw [sum_comm]
  refine sum_le_sum fun E _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_relations_le b g S hmem hli E)
    (faultWeight_nonneg hr hr' E)

omit [Fintype β] in
/-- The empty class gives exactly the expected number of directly surviving rows. -/
theorem classMass_empty (r : β → ℝ) :
    classMass b g r ∅ = ∑ i, ∏ j ∈ blocks b (g i), (1 - r j) := by
  have h (A : Finset κ) : relations b g ∅ A = A.card := by
    have hz : project b ∅ ∘ g = fun _ => 0 := by
      funext i k
      cases k <;> simp [project]
    have hbot : span F2 ((fun _ : κ => (0 : Symp ι F2)) '' (A : Set κ)) = ⊥ := by
      refine eq_bot_iff.2 (span_le.2 ?_)
      rintro _ ⟨i, _, rfl⟩
      exact zero_mem _
    rw [relations, rowNullity, hz, hbot, finrank_bot, Nat.sub_zero]
  simp only [classMass, prod_empty, one_mul, sdiff_empty, empty_subset, filter_true,
    univ_inter, h]
  simpa only [sites_id, id] using
    expected_card (id : κ → κ) (fun i => ∏ j ∈ blocks b (g i), (1 - r j))

end GroupLoss
