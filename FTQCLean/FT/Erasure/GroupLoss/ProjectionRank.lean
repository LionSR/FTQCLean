/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.LocalRadical

/-!
# Counting the dimensions forgotten by the commutation code

The kernel inside the stabilizer can be smaller than the sum of the local
radicals. The difference counts logical operators, and so already contributes
to the leakage. The remaining stabilizers can be counted through the shortened
classical commutation code on the surviving or the erased flags.
-/

open Finset Module Submodule

namespace GroupLoss

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
  (b : ι → β) (S : StabCode ι) (g : κ → Symp ι F2)

/-- Stabilizers whose single-group pieces commute separately with every check. -/
def hidden : Submodule F2 (Symp ι F2) := S.hat ⊓ LinearMap.ker (commBits b g)

theorem commCode_rank :
    finrank F2 (commCode b g S) + finrank F2 (hidden b S g) = S.rank :=
  Submodule.finrank_map_add_finrank_inf_ker (commBits b g) S.hat

/-- The kernel dimension supported inside a specified set of groups. -/
noncomputable def hiddenDim (E : Finset β) : ℕ :=
  finrank F2 (LinearCode.flagPart (Sum.elim b b) (hidden b S g) E)

theorem hidden_part (E : Finset β) :
    LinearCode.flagPart (Sum.elim b b) (hidden b S g) E =
      hidden b S g ⊓ Symp.supported (Fintype.preimage b E : Set ι) := by
  ext v
  rw [LinearCode.mem_flagPart, Submodule.mem_inf, Symp.mem_supported]
  simp [Sum.forall, forall_and]

variable [Fintype β]

/-- Every stabilizer with zero local commutation bits splits into local
radical elements. -/
theorem hidden_le_radicals (he : span F2 (Set.range g) = S.hat) :
    hidden b S g ≤ radicals b S univ := by
  intro v hv
  have h : commBits b g v = 0 := hv.2
  have hsub := project_mem_radicals b S g he hv.1 (E := univ) (fun j _ k => congrFun h (j, k))
  rwa [← sum_project, sum_project_univ] at hsub

/-- If all individual loss groups are correctable, all radical elements
are stabilizers. -/
theorem radicals_le_hidden (hg : ∀ k, g k ∈ S.hat)
    (hc : ∀ j, S.CorrectsErasure (Fintype.preimage b {j})) : radicals b S univ ≤ hidden b S g := by
  refine le_inf (Finset.sup_le_iff.2 fun j _ => ?_) (radicals_le_ker b S g hg _)
  intro v hv
  exact StabCode.correctsErasure_iff_symp.1 (hc j) ⟨hv.2, radical_supported b S j hv⟩

omit [Fintype β] in
/-- The part of the direct sum of radicals outside the stabilizer leaks. -/
theorem radicals_le_logical_add_hidden (hg : ∀ k, g k ∈ S.hat) (E : Finset β) :
    (∑ j ∈ E, finrank F2 (radical b S j)) ≤ S.logicalCount (Fintype.preimage b E) + hiddenDim b S g
        E := by
  let V := Symp.supported (Fintype.preimage b E : Set ι) (K := F2)
  have hsup : radicals b S E ⊔ (S.hat ⊓ V) ≤ Symp.dual S.hat ⊓ V :=
    sup_le (le_inf (radicals_le_dual b S E) (radicals_supported b S E))
      (inf_le_inf_right _ S.hat_le_dual)
  have hinf : radicals b S E ⊓ (S.hat ⊓ V) ≤ hidden b S g ⊓ V :=
    le_inf (le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (radicals_le_ker b S g hg E))) (inf_le_right.trans inf_le_right)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (radicals b S E) (S.hat ⊓ V)
  have h₁ := Submodule.finrank_mono hsup
  have h₂ := Submodule.finrank_mono hinf
  rw [← finrank_radicals, hiddenDim, hidden_part, StabCode.logicalCount]
  change finrank F2 (radicals b S E) ≤
      finrank F2 (Symp.dual S.hat ⊓ V : Submodule F2 (Symp ι F2)) -
        finrank F2 (S.hat ⊓ V : Submodule F2 (Symp ι F2)) +
          finrank F2 (hidden b S g ⊓ V : Submodule F2 (Symp ι F2))
  omega

variable [Fintype κ]

/-- Dimension of the commutation code shortened to a set of loss flags. -/
noncomputable def commDim (E : Finset β) : ℕ :=
  finrank F2 (LinearCode.flagPart Prod.fst (commCode b g S) E)

theorem stabilizerCount_le_comm_add_hidden (E : Finset β) :
    S.stabilizerCount (Fintype.preimage b E) ≤ commDim b S g E + hiddenDim b S g E := by
  let V := S.hat ⊓ Symp.supported (Fintype.preimage b E : Set ι)
  have h : V.map (commBits b g) ≤ LinearCode.flagPart Prod.fst (commCode b g S) E := by
    rintro _ ⟨v, hv, rfl⟩
    refine (LinearCode.mem_flagPart _).2 ⟨⟨v, hv.1, rfl⟩, ?_⟩
    rintro ⟨j, k⟩ hj
    rw [commBits_apply, project_zero_of_support b hv.2 hj, map_zero]
  have he : V ⊓ LinearMap.ker (commBits b g) = hidden b S g ⊓ Symp.supported (Fintype.preimage b E
      : Set ι) :=
    inf_right_comm _ _ _
  rw [StabCode.stabilizerCount, commDim, hiddenDim, hidden_part]
  change finrank F2 V ≤ _
  rw [← Submodule.finrank_map_add_finrank_inf_ker (commBits b g) V, he]
  exact Nat.add_le_add_right (Submodule.finrank_mono h) _

/-- Lift a commutation word supported on the survivors. Its pieces on the
lost groups can only lie in the local radicals. -/
theorem comm_add_hidden_le_survivors (he : span F2 (Set.range g) = S.hat) (E : Finset β) :
    commDim b S g Eᶜ + finrank F2 (hidden b S g) ≤
      S.stabilizerCount (Fintype.preimage b E)ᶜ + ∑ j ∈ E, finrank F2 (radical b S j) := by
  let T := commBits b g
  let U := LinearCode.flagPart Prod.fst (commCode b g S) Eᶜ
  let D := S.hat ⊓ U.comap T
  have hU : D.map T = U := by
    rw [show D = S.hat ⊓ U.comap T from rfl, ← Submodule.map_inf_eq_map_inf_comap]
    exact inf_eq_right.2 inf_le_left
  have hN : D ⊓ LinearMap.ker T = hidden b S g := by
    apply le_antisymm (inf_le_inf_right _ inf_le_left)
    intro v hv
    have hz : T v = 0 := hv.2
    exact ⟨⟨hv.1, Submodule.mem_comap.2 (by rw [hz]; exact zero_mem U)⟩, hv.2⟩
  have hR : D.map (project b E) ≤ radicals b S E := by
    rintro _ ⟨v, hv, rfl⟩
    apply project_mem_radicals b S g he hv.1
    have h : T v ∈ U := hv.2
    exact fun j hj k => ((LinearCode.mem_flagPart _).1 h).2 (j, k) (by simpa)
  have hK : D ⊓ LinearMap.ker (project b E) ≤ S.hat ⊓ Symp.supported (↑(Fintype.preimage b E)ᶜ
      : Set ι) := by
    rw [coe_compl]
    exact fun v hv => ⟨hv.1.1, Symp.mem_supported_compl_of_restrict_eq_zero hv.2⟩
  have hd := Submodule.finrank_map_add_finrank_inf_ker T D
  rw [hU, hN] at hd
  rw [← finrank_radicals, StabCode.stabilizerCount]
  change finrank F2 U + _ ≤ _
  rw [hd, ← Submodule.finrank_map_add_finrank_inf_ker (project b E) D, add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono hK) (Submodule.finrank_mono hR)

end GroupLoss
