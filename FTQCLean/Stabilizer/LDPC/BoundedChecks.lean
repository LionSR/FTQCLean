/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Syndrome

/-!
# Simultaneous row and column bounds for stabilizer checks

A finite generating family may have redundant checks. Its incidence at a qubit
counts all generators supported there, whatever the Pauli direction.
-/

open Finset

namespace StabCode

variable {ι α β : Type*} [Fintype ι] {S : StabCode ι} {g : α → Pauli ι}

/-- A generating family can be certified by testing the normalizer. -/
theorem isGeneratedBy_of_normalizer (hg : ∀ j, g j ∈ S)
    (h : ∀ P, (∀ j, Commute (g j) P) → P ∈ S.normalizer) :
    S.IsGeneratedBy g := by
  have hle : Subgroup.closure (Set.range g) ≤ S.toSubgroup :=
    (Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr hg)
  let T := ofChecks g (fun hn => S.neg_one_notMem' (hle hn))
  have hTS : T ≤ S := hle
  have he : Symp.dual T.hat ≤ Symp.dual S.hat := by
    intro v hv
    have hp : (GenPauli.ofSymp v : Pauli ι) ∈ T.normalizer := by
      rwa [mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    have hgT : T.IsGeneratedBy g := rfl
    have := mem_normalizer_iff_toSymp.mp (h _ fun j => hp _ (hgT.mem j))
    rwa [GenPauli.toSymp_ofSymp] at this
  have hTS' := Symp.dual_le_dual he
  rw [Symp.dual_dual, Symp.dual_dual] at hTS'
  rw [← eq_of_le_of_hat_le hTS hTS']
  rfl

/-- The normalizer test in terms of any generating family. -/
theorem IsGeneratedBy.normalizer_iff (hg : S.IsGeneratedBy g) {P : Pauli ι} :
    P ∈ S.normalizer ↔ ∀ j, Commute (g j) P :=
  hg.syndrome_eq_zero_iff.symm.trans Pauli.syndrome_eq_zero_iff

variable [DecidableEq ι] [Fintype α] [Fintype β]

/-- Number of checks with nonidentity action on a qubit. -/
def checkDegree (g : α → Pauli ι) (i : ι) : ℕ := #{j | i ∈ (g j).support}

theorem checkDegree_sum (f : α ⊕ β → Pauli ι) (i : ι) :
    checkDegree f i = checkDegree (fun j => f (.inl j)) i +
      checkDegree (fun j => f (.inr j)) i := by
  simp only [checkDegree, card_filter, Fintype.sum_sum_type]

/-- A stabilizer admits a finite family of generators of weight at most
`w` with at most `l` checks touching each qubit. -/
def HasBoundedChecks (S : StabCode ι) (w l : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (M : κ → Pauli ι), S.IsGeneratedBy M ∧
    (∀ j, (M j).weight ≤ w) ∧ ∀ i, checkDegree M i ≤ l

theorem HasBoundedChecks.mono {w l w' l' : ℕ} (h : S.HasBoundedChecks w l)
    (hw : w ≤ w') (hl : l ≤ l') : S.HasBoundedChecks w' l' := by
  obtain ⟨κ, _, M, hM, hr, hc⟩ := h
  exact ⟨κ, ‹Fintype κ›, M, hM, fun j => (hr j).trans hw, fun i => (hc i).trans hl⟩

/-- A fixed inner code needs at most one check per nonlogical qubit. -/
theorem boundedChecks_of_rank (S : StabCode ι) :
    S.HasBoundedChecks (Fintype.card ι) S.rank := by
  obtain ⟨g, hg⟩ := S.exists_isBasis
  refine ⟨_, inferInstance, g, hg.isGeneratedBy, fun j => ?_, fun i => ?_⟩
  · rw [GenPauli.weight_eq_card_support]
    exact card_le_univ _
  · exact (card_le_univ _).trans (Fintype.card_fin _).le

end StabCode
