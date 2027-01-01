/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.InformationSet
import FTQCLean.FT.Erasure.GroupLoss.CheckClasses
import FTQCLean.Stabilizer.LDPC.LocalSyndrome

/-!
# A classical code of local commutation bits

For each check and each physical loss group, record the commutator of that
check with a stabilizer restricted to that group. These bits have even parity
over the groups touched by the check. The image of the stabilizer thus has
local recovery sets controlled by the check weight, regardless of degeneracy.
-/

open Finset Module Submodule

namespace GroupLoss

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
  (b : ι → β) (g : κ → Symp ι F2)

theorem project_zero {j : β} {v : Symp ι F2} (h : j ∉ blocks b v) :
    project b {j} v = 0 := by
  have he : blocks b v ∩ {j} = ∅ := by ext i; by_cases hi : i = j <;> simp [hi, h]
  rw [← project_inter_blocks, he]
  funext i
  cases i <;> simp [project]

theorem project_zero_of_support {j : β} {v : Symp ι F2} {E : Finset β}
    (hv : v ∈ Symp.supported (Fintype.preimage b E : Set ι)) (hj : j ∉ E) :
        project b {j} v = 0 := by
  apply project_zero
  rintro h
  obtain ⟨i, hi, rfl⟩ := mem_image.1 h
  exact hj (Fintype.mem_preimage.1 (Symp.mem_supported_iff.1 hv hi))

theorem project_eq_self {j : β} {v : Symp ι F2}
    (hv : v ∈ Symp.supported (Fintype.preimage b {j} : Set ι)) : project b {j} v = v :=
  Symp.restrict_eq_self_iff.2 hv

theorem project_project {k j : β} (h : k ≠ j) (v : Symp ι F2) :
    project b {k} (project b {j} v) = 0 :=
  project_zero_of_support b (Symp.restrict_mem_supported _ _) (by simpa)

/-- Sum of the single-group components on any set of flags. -/
theorem sum_project (E : Finset β) (v : Symp ι F2) :
    ∑ j ∈ E, project b {j} v = project b E v := by
  funext i
  cases i <;> simp [Finset.sum_apply, project]

theorem sum_project_univ [Fintype β] (v : Symp ι F2) : ∑ j, project b {j} v = v := by
  rw [sum_project]
  funext i
  cases i <;> simp [project]

/-- The bit at (j,k) records the local commutation with check k on group j. -/
def commBits : Symp ι F2 →ₗ[F2] (β × κ → F2) :=
  LinearMap.pi fun x => (Symp.form (g x.2)).comp (project b {x.1})

@[simp] theorem commBits_apply (v : Symp ι F2) (j : β) (k : κ) :
    commBits b g v (j, k) = Symp.form (g k) (project b {j} v) := rfl

theorem commBits_off_check {j : β} {k : κ} (hj : j ∉ blocks b (g k)) (v : Symp ι F2) :
    commBits b g v (j, k) = 0 := by
  rw [commBits_apply]
  change Symp.form _ (Symp.restrict _ _) = _
  rw [← Symp.form_restrict_left, show Symp.restrict _ (g k) = 0 from project_zero b hj,
    map_zero, LinearMap.zero_apply]

variable (S : StabCode ι)

/-- Classical image of the stabilizer under all local commutation tests. -/
def commCode : LinearCode F2 (β × κ) := S.hat.map (commBits b g)

variable [Fintype β]

theorem sum_commBits (hg : ∀ k, g k ∈ S.hat) {v : Symp ι F2} (hv : v ∈ S.hat) (k : κ) :
    ∑ j, commBits b g v (j, k) = 0 := by
  simp only [commBits_apply, ← map_sum, sum_project_univ]
  exact Symp.mem_dual.1 (S.hat_le_dual hv) _ (hg k)

omit [Fintype β] in
/-- **Local recovery from the other groups of a check.** -/
theorem commCode_recovery [Finite β] (hg : ∀ k, g k ∈ S.hat) {w : ℕ}
    (hw : ∀ k, (blocks b (g k)).card ≤ w) :
    LinearCode.HasRecovery Prod.fst (commCode b g S) (w - 1) := by
  let := Fintype.ofFinite β
  rintro ⟨j, k⟩
  by_cases hj : j ∈ blocks b (g k)
  · refine ⟨(blocks b (g k)).erase j, notMem_erase _ _, ?_, ?_⟩
    · rw [card_erase_of_mem hj]
      exact Nat.sub_le_sub_right (hw k) _
    rintro _ ⟨v, hv, rfl⟩ h
    have he := sum_commBits b g S hg hv k
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => ?_)] at he
    · exact he
    by_cases hmem : i ∈ blocks b (g k)
    · exact h (i, k) (mem_erase.2 ⟨hi, hmem⟩)
    exact commBits_off_check b g hmem _
  refine ⟨∅, notMem_empty _, by simp, ?_⟩
  rintro _ ⟨v, _, rfl⟩ _
  exact commBits_off_check b g hj v

end GroupLoss
