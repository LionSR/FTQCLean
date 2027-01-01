/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckTriples
import FTQCLean.Stabilizer.Distance

/-!
# Double errors that cannot safely be flagged

An error is forced to pass silently if it shares a syndrome
with a mandatory correction (weight at most one) but belongs
to a different coset. We count supports, allowing the Pauli
labels to be chosen adversarially. The definition is intrinsic
to the code, including for degenerate stabilizers.
-/

open Finset Symp Symp.Checks

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {U : Finset ι} {a b : Symp ι F2}

/-- The two words are indistinguishable but need inequivalent corrections. -/
def Confused (S : StabCode ι) (a b : Symp ι F2) : Prop :=
  a - b ∈ dual S.hat ∧ a - b ∉ S.hat

theorem Confused.cost {d : ℕ} (h : S.Confused a b) (hd : S.DistGE d) :
    d ≤ weight a + weight b := by
  have h₁ := le_of_not_gt (fun ht => h.2 (distGE_iff_symp.mp hd _ h.1 ht))
  rw [sub_eq_add_neg] at h₁
  exact h₁.trans ((weight_add_le _ _).trans_eq (by rw [weight_neg]))

/-- Supports of doubles which some Pauli labeling makes
indistinguishable from a single error or the identity. -/
noncomputable def silentPairs (S : StabCode ι) : Finset (Finset ι) := by
  classical
  exact (univ.powersetCard 2).filter fun U =>
    ∃ a b, support a = U ∧ weight b ≤ 1 ∧ S.Confused a b

theorem mem_silentPairs :
    U ∈ S.silentPairs ↔ #U = 2 ∧ ∃ a b, support a = U ∧ weight b ≤ 1 ∧ S.Confused a b := by
  classical
  simp only [silentPairs, mem_filter, mem_powersetCard, subset_univ, true_and]

theorem silentPairs_card (U : Finset ι) (h : U ∈ S.silentPairs) : #U = 2 :=
  (mem_silentPairs.mp h).1

theorem silentPairs_le (S : StabCode ι) :
    #S.silentPairs ≤ (Fintype.card ι).choose 2 := by
  rw [← card_univ, ← card_powersetCard]
  exact card_le_card (fun U h => mem_powersetCard.mpr ⟨subset_univ _, silentPairs_card U h⟩)

theorem Confused.pair (h : S.Confused a b) (hd : S.DistGE 3)
    (hu : a.support ⊆ U) (hc : #U = 2) (hb : weight b ≤ 1) : U ∈ S.silentPairs := by
  have hw := h.cost hd
  exact mem_silentPairs.mpr ⟨hc, a, b, eq_of_subset_of_card_le hu (by
    change #U ≤ weight a
    omega), hb, h⟩

theorem DistGE.no_silentPairs (hd : S.DistGE 4) : S.silentPairs = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro U hu
  obtain ⟨hc, a, b, rfl, hb, h⟩ := mem_silentPairs.mp hu
  have := h.cost hd
  change weight a = 2 at hc
  omega

/-- Under single-error correction, no forced silent double
is exactly the distance-four condition. -/
theorem no_silentPairs_iff (hd : S.DistGE 3) : S.silentPairs = ∅ ↔ S.DistGE 4 := by
  classical
  refine ⟨fun he => distGE_iff_symp.mpr ?_, DistGE.no_silentPairs⟩
  intro v hv hw
  by_contra hn
  have hp : weight v = 3 := by
    have := le_of_not_gt (fun hh => hn (distGE_iff_symp.mp hd _ hv hh))
    omega
  obtain ⟨p, q, r, hij, rfl⟩ := three_letters hp
  have hc : S.Confused (letter p + letter q) (-letter r) := by
    unfold Confused
    rw [sub_neg_eq_add]
    exact ⟨hv, hn⟩
  have hm := hc.pair hd (U := {p.1, q.1})
    ((support_add_subset _ _).trans (by simp)) (by simp [hij]) (by simp)
  simp [he] at hm

end StabCode
