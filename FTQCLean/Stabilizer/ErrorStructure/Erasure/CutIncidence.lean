/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CutPacking

/-!
# Check incidences on a partition into correctable blocks

Let `E` be the sum of the forced ebits. Exactly `E - k` independent
stabilizers remain after quotienting by all stabilizers internal to
individual blocks. These directions must generate `2 E` incidences of
noncentral labels on the blocks. Thus if each supplied generator meets
at most `w` blocks, then `2 E + w k ≤ w E`. This requires no degree bound.
-/

open Module Symp Finset

namespace StabCode

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  {S : StabCode ι} {G : κ → Pauli ι} {w : ℕ}

local notation "Space" => Submodule F2 (Symp ι F2)

/-- One global completion is enough for all blocks. A missing independent
direction costs only the number of blocks touched by its representative. -/
theorem IsGeneratedBy.sum_restriction_loss (hG : S.IsGeneratedBy G) (f : ι → β)
    (hw : ∀ j, ((G j).support.image f).card ≤ w) {V : Submodule F2 (Symp ι F2)}
    (hv : V ≤ S.hat) :
    (∑ i, finrank F2 (S.cutSpace (Fintype.fiber f i))) ≤
      (∑ i, finrank F2 (V.map (Symp.restrict (Fintype.fiber f i : Set ι)))) +
        w * (S.rank - finrank F2 V) := by
  classical
  obtain ⟨J, hj, _, hfill⟩ := complete_from_checks _ _ V hG.hat_eq hv
  let A := fun j => (G j).support.image f
  let J' := fun i => J.filter (fun j => i ∈ A j)
  have hc : (∑ i, (J' i).card) ≤ w * (S.rank - finrank F2 V) := by
    have hJ : J.card ≤ S.rank - finrank F2 V := Nat.le_sub_of_add_le hj
    simp only [J', card_filter]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => w) (fun j _ => ?_)).trans ?_
    · simpa only [← card_filter, filter_mem_eq_inter, univ_inter] using hw j
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hJ
  refine le_trans ?_ (Nat.add_le_add_left hc _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let r := Symp.restrict (K := F2) (Fintype.fiber f i : Set ι)
  let extra := Submodule.span F2 (Set.range fun j : ↥(J' i) => r (G j).toSymp)
  have he : finrank F2 extra ≤ (J' i).card :=
    (finrank_range_le_card (R := F2) (fun j : ↥(J' i) => r (G j).toSymp)).trans_eq
      (Fintype.card_coe _)
  have hs : S.cutSpace (Fintype.fiber f i) ≤ V.map r ⊔ extra := by
    apply Submodule.map_le_iff_le_comap.2
    apply hfill
    · exact Submodule.map_le_iff_le_comap.1 le_sup_left
    intro j h
    rw [Submodule.mem_comap]
    by_cases hz : r (G j).toSymp = 0
    · rw [hz]
      exact Submodule.zero_mem _
    have hm : j ∈ J' i := mem_filter.mpr ⟨h, mem_image_of_restrict_ne_zero hz⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j, hm⟩, rfl⟩)
  exact (Submodule.finrank_mono hs).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left he _))

/-- Checks assembled solely from pieces internal to the blocks. -/
private def internalSpace (S : StabCode ι) (f : ι → β) : Space :=
  S.hat ⊓ ⨅ i, S.hat.comap (Symp.restrict (Fintype.fiber f i : Set ι))

omit [Fintype β] in
private theorem internal_inf (S : StabCode ι) (f : ι → β) (i : β) :
    internalSpace S f ⊓ supported (Fintype.fiber f i : Set ι) =
      S.hat ⊓ supported (Fintype.fiber f i : Set ι) := by
  refine le_antisymm (inf_le_inf_right _ inf_le_left) ?_
  rintro v ⟨hv, hi⟩
  refine ⟨⟨hv, (Submodule.mem_iInf _).mpr fun j => ?_⟩, hi⟩
  rw [Submodule.mem_comap]
  by_cases hj : i = j
  · subst j
    rwa [restrict_eq_self_iff.mpr hi]
  have hh : (Fintype.fiber f i : Set ι) ⊆ (Fintype.fiber f j : Set ι)ᶜ :=
    fun _ h h' => hj ((Fintype.mem_fiber.mp h).symm.trans (Fintype.mem_fiber.mp h'))
  rw [restrict_eq_zero_of_mem_supported_compl (supported_mono hh hi)]
  exact Submodule.zero_mem _

/-- **Block incidence converse.** If a generating set touches at most
`w` correctable blocks per check, then the sum `E` of the forced cut
ebits satisfies `2 E + w k ≤ w E`. Blocks can have arbitrary sizes. -/
theorem IsGeneratedBy.cut_incidence (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (Fintype.fiber f i : Set ι))
    (hw : ∀ j, ((G j).support.image f).card ≤ w) :
    let E := ∑ i, S.cutEbits (Fintype.fiber f i)
    2 * E + w * S.numLogical ≤ w * E := by
  intro E
  let V := internalSpace S f
  let B := Fintype.fiber f
  let a := fun i => finrank F2 (S.hat ⊓ supported (B i : Set ι) : Space)
  have hv : V ≤ S.hat := inf_le_left
  have hi : (∑ i, a i) ≤ finrank F2 V := by
    have he := sum_finrank_inf_supported_le univ B (pairwiseDisjoint_block f univ) V
    refine le_trans ?_ he
    exact sum_le_sum fun i _ => Submodule.finrank_mono (internal_inf S f i).ge
  have hn : E + ∑ i, a i = Fintype.card ι := by
    have he := sum_congr (s₁ := univ) rfl fun i _ => (hc i).cutEbits_add
    have hu : univ.biUnion B = univ := by ext; simp [B]
    rw [sum_add_distrib, ← card_biUnion (pairwiseDisjoint_block f univ), hu, card_univ] at he
    exact he
  have hdim : (∑ i, a i) + 2 * E = ∑ i, finrank F2 (S.cutSpace (B i)) := by
    rw [show E = ∑ i, S.cutEbits (B i) from rfl, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have he := finrank_eq_radical_add_two_mul_ebitNum (S.cutSpace (Fintype.fiber f i))
    rw [(hc i).radical_cutSpace] at he
    exact he.symm
  have hsmall : (∑ i, finrank F2 (V.map (Symp.restrict (B i : Set ι)))) ≤ ∑ i, a i := by
    refine sum_le_sum fun i _ => Submodule.finrank_mono ?_
    rintro _ ⟨v, h, rfl⟩
    exact ⟨(Submodule.mem_iInf _).mp h.2 i, restrict_mem_supported _ _⟩
  have hcost := hdim.le.trans ((hG.sum_restriction_loss f hw hv).trans
    (Nat.add_le_add_right hsmall _))
  have h₁ : 2 * E ≤ w * (S.rank - finrank F2 V) := Nat.le_of_add_le_add_left hcost
  have h₂ : S.rank - finrank F2 V + S.numLogical ≤ E := by
    have hr := S.rank_add_numLogical
    have hv' : finrank F2 V ≤ S.rank := Submodule.finrank_mono hv
    omega
  refine (Nat.add_le_add_right h₁ _).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ h₂

omit [DecidableEq ι] in
/-- On the singleton partition this gives the elementary rate bound,
including codes with fixed qubits and dependent generators. -/
theorem IsGeneratedBy.weight_rate (hG : S.IsGeneratedBy G) (hd : S.DistGE 2)
    (hw : ∀ j, (G j).support.card ≤ w) :
    w * S.numLogical ≤ (w - 2) * Fintype.card ι := by
  classical
  have hb (i : ι) : Fintype.fiber id i = {i} := by ext; simp
  have hc (i : ι) : S.IsCorrectable (Fintype.fiber id i : Set ι) :=
    isCorrectable_of_card_lt hd _ (by simp [hb])
  have hs := hG.cut_incidence id hc (fun j => card_image_le.trans (hw j))
  have hn : ∑ i, S.cutEbits (Fintype.fiber id i) ≤ Fintype.card ι := by
    have he (i : ι) : S.cutEbits (Fintype.fiber id i) ≤ 1 :=
      (Nat.le_add_right _ _).trans_eq ((hc i).cutEbits_add.trans (by simp [hb]))
    simpa using sum_le_sum (s := univ) fun i _ => he i
  refine le_trans ?_ (Nat.mul_le_mul_left (w - 2) hn)
  rw [Nat.sub_mul]
  exact Nat.le_sub_of_add_le ((add_comm _ _).trans_le hs)

end StabCode
