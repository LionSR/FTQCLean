/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.ComponentInterval
import FTQCLean.Stabilizer.ErrorStructure.Barriers.BarrierShell
import FTQCLean.Symplectic.Restriction

/-!
# Check graph of a Pauli family

A connected component of an error support can be removed without
changing the syndrome on checks touching other components. The same
holds for an error supported inside a larger set decomposed this way.
-/

open Finset SimpleGraph Symp

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {G : κ → Pauli ι} {w δ : ℕ}

/-- Two distinct sites are adjacent if some check acts on both. -/
def checkInteraction (G : κ → Pauli ι) : SimpleGraph ι where
  Adj i i' := i ≠ i' ∧ ∃ j, i ∈ (G j).support ∧ i' ∈ (G j).support
  symm := by
    constructor
    rintro _ _ ⟨h, j, h₁, h₂⟩
    exact ⟨h.symm, j, h₂, h₁⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype κ] [DecidableEq ι]

theorem checkInteraction_degree_le [DecidableRel (checkInteraction G).Adj]
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (i : ι) :
    #((checkInteraction G).neighborFinset i) ≤ δ * (w - 1) := by
  let J := univ.filter fun j => i ∈ (G j).support
  calc
    _ ≤ #(J.biUnion fun j => (G j).support.erase i) := card_le_card fun i' hi' => by
      obtain ⟨h, j, hj, hj'⟩ := (mem_neighborFinset _ _ _).1 hi'
      exact mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, mem_erase.2 ⟨h.symm, hj'⟩⟩
    _ ≤ ∑ j ∈ J, #((G j).support.erase i) := card_biUnion_le
    _ ≤ ∑ _j ∈ J, (w - 1) := by
      refine sum_le_sum fun j hj => ?_
      rw [card_erase_of_mem (mem_filter.1 hj).2]
      exact Nat.sub_le_sub_right (hw j) _
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hδ i)

/-- Checks meeting a set of sites. -/
def incidentChecks (G : κ → Pauli ι) (C : Finset ι) : Finset κ :=
  univ.filter fun j => ∃ i ∈ C, i ∈ (G j).support

theorem mem_incidentChecks {j : κ} {C : Finset ι} :
    j ∈ incidentChecks G C ↔ ∃ i ∈ C, i ∈ (G j).support := by
  simp [incidentChecks]

theorem card_incidentChecks_le (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (C : Finset ι) : #(incidentChecks G C) ≤ #C * δ := by
  classical
  have he : incidentChecks G C = C.biUnion (fun i => {j | i ∈ (G j).support}) := by
    ext j
    simp [mem_incidentChecks]
  rw [he]
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => hδ i).trans ?_)
  rw [sum_const, smul_eq_mul]

variable {D C : Finset ι} {p : Symp ι F2}

theorem support_restrict_finset (C : Finset ι) (p : Symp ι F2) :
    support (restrict (C : Set ι) p) = C ∩ support p := by
  rw [support_restrict]
  ext i
  simp [and_comm]

omit [Fintype κ] [DecidableEq ι] in
private theorem syndrome_nonzero_meets {j : κ} (h : sympSyndromeHom G p j ≠ 0) :
    ∃ i ∈ support p, i ∈ (G j).support := by
  by_contra! hn
  apply h
  change form (G j).toSymp (GenPauli.ofSymp (φ := F2.toPhase) p).toSymp = 0
  rw [GenPauli.toSymp_ofSymp]
  exact form_eq_zero_of_disjoint
    (s := ((G j).support : Set ι)) (t := (support p : Set ι))
    (Set.disjoint_left.2 fun i hi hp => hn i hp hi)
    (mem_supported_iff.2 Set.Subset.rfl) (mem_supported_iff.2 Set.Subset.rfl)

/-- Restriction to a union of components masks the syndrome on the
checks outside that union. -/
theorem syndrome_restrict [DecidableEq κ] (hp : support p ⊆ D)
    (hc : (checkInteraction G).ClosedWithin D C) (j : κ) :
    sympSyndromeHom G (restrict (C : Set ι) p) j =
      if j ∈ incidentChecks G C then sympSyndromeHom G p j else 0 := by
  split_ifs with hj
  · have hh : sympSyndromeHom G (restrict (C : Set ι)ᶜ p) j = 0 := by
      by_contra hn
      obtain ⟨k, hk, hkj⟩ := syndrome_nonzero_meets hn
      rw [support_restrict] at hk
      obtain ⟨hk, hn⟩ := mem_filter.1 hk
      obtain ⟨i, hi, hij⟩ := mem_incidentChecks.1 hj
      exact hn (hc i hi k (hp hk) ⟨fun he => hn (he ▸ hi), j, hij, hkj⟩)
    have ha := congrFun (congrArg (sympSyndromeHom G) (restrict_add_compl (C : Set ι) p)) j
    rwa [map_add, Pi.add_apply, hh, add_zero] at ha
  · by_contra hn
    obtain ⟨k, hk, hkj⟩ := syndrome_nonzero_meets hn
    rw [support_restrict_finset] at hk
    exact hj (mem_incidentChecks.2 ⟨k, (mem_inter.1 hk).1, hkj⟩)

/-- Both pieces have exactly the checks they contribute to the full
syndrome. In particular no violated check is counted twice. -/
theorem hammingNorm_split (hc : (checkInteraction G).ClosedWithin (support p) C) :
    hammingNorm (sympSyndromeHom G (restrict (C : Set ι) p)) +
      hammingNorm (sympSyndromeHom G (restrict (C : Set ι)ᶜ p)) =
        hammingNorm (sympSyndromeHom G p) := by
  classical
  let T := univ.filter fun j => sympSyndromeHom G p j ≠ 0
  have hl : univ.filter (fun j => sympSyndromeHom G (restrict (C : Set ι) p) j ≠ 0) =
      T.filter (· ∈ incidentChecks G C) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, T, syndrome_restrict (Subset.refl _) hc]
    by_cases hj : j ∈ incidentChecks G C <;> simp [hj]
  have hr : univ.filter (fun j => sympSyndromeHom G (restrict (C : Set ι)ᶜ p) j ≠ 0) =
      T.filter (· ∉ incidentChecks G C) := by
    ext j
    have ha := congrFun (congrArg (sympSyndromeHom G) (restrict_add_compl (C : Set ι) p)) j
    rw [map_add, Pi.add_apply, syndrome_restrict (Subset.refl _) hc] at ha
    simp only [mem_filter, mem_univ, true_and, T]
    by_cases hj : j ∈ incidentChecks G C
    · rw [ite_eq_left hj, add_eq_left] at ha
      simp [ha, hj]
    · rw [ite_eq_right hj, zero_add] at ha
      simp [ha, hj]
  unfold hammingNorm
  rw [hl, hr]
  exact card_filter_add_card_filter_not _

end StabCode
