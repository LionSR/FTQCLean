/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.CheckViews
import FTQCLean.Stabilizer.TopologicalCodes.BPT.Cleaning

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
  Symp.restrict (Fintype.preimage b D : Set ι)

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

variable (g : κ → Symp ι F2)

/-- Group restrictions of the original binary Pauli rows. -/
def stabilizerViews : CheckViews β κ (Symp ι F2) where
  flags i := blocks b (g i)
  view D := project b D ∘ g
  empty := by
    funext i k
    cases k <;> simp [project]
  inter i E := project_inter_blocks b (g i) E

variable [Fintype κ] [Fintype β]

omit [Fintype β] in
/-- An independent basis of original checks sends relations on erased sites
to independent stabilizers on the surviving sites. -/
theorem nullity_le_stabilizerCount (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) (E : Finset β) :
    rowNullity F2 (project b E ∘ g) univ ≤ S.stabilizerCount (Fintype.preimage b E)ᶜ := by
  rw [rowNullity.comp_eq F2 g _ hli]
  have hs : span F2 (Set.range g) ≤ S.hat := span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hmem i)
  have hp : LinearMap.ker (project b E) ≤
      (Symp.supported ((Fintype.preimage b E)ᶜ : Finset ι) : Submodule F2 (Symp ι F2)) := by
    rw [coe_compl]
    exact fun _ hv => Symp.mem_supported_compl_of_restrict_eq_zero (LinearMap.mem_ker.1 hv)
  exact Submodule.finrank_mono (inf_le_inf hs hp)

/-- Pointwise lower bound from the exact erasure classes. -/
theorem sum_relations_le (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) (E : Finset β) :
    ∑ D, (stabilizerViews b g).relations D (univ.filter fun i => blocks b (g i) ∩ E = D) ≤
      S.stabilizerCount (Fintype.preimage b E)ᶜ :=
  ((stabilizerViews b g).sum_relations_le E).trans
    (Nat.cast_le.2 (nullity_le_stabilizerCount b g S hmem hli E))

theorem meanNullity_le (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (stabilizerViews b g).meanNullity r ≤ meanSurviving b S r :=
  sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (nullity_le_stabilizerCount b g S hmem hli E)) (faultWeight_nonneg hr hr' E)

/-- **Erasure class bound in expectation.** Rows may share any number of flags. -/
theorem sum_classMass_le [DecidableEq κ] (S : StabCode ι) (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    ∑ D, (stabilizerViews b g).classMass r D ≤ meanSurviving b S r :=
  ((stabilizerViews b g).sum_classMass_le hr hr').trans (meanNullity_le b g S hmem hli hr hr')

end GroupLoss
