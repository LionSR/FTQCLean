/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.PeriodPacking
import FTQCLean.Stabilizer.Concatenation.StabInterleavedConcatenation

/-!
# Independent copies eliminate syndrome periods

For any stabilizer code, taking more independent copies than the
error radius makes the original code the largest seed. In particular
this holds for long checks with arbitrary redundancy.
-/

open Symp Pauli Pauli.Interleave Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {d e : ℕ}

namespace Pauli.Interleave

theorem weight_colSlice_le (P : Pauli (ι × κ)) (k : κ) : (colSlice P k).weight ≤ P.weight := by
  apply card_le_card_of_injOn (fun i => (i, k))
  · intro i hi
    exact Symp.mem_support.2 ((Symp.mem_support (v := (colSlice P k).toSymp) (i := i)).1 hi)
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem embedCol_mem_supported [DecidableEq κ] (P : Pauli ι) (k : κ) :
    (embedCol k P).toSymp ∈ supported {a | a.2 = k} := by
  intro j hj
  have hn : j.2 ≠ k := hj
  change (embedCol k P).x j = 0 ∧ (embedCol k P).z j = 0
  simp [hn]

end Pauli.Interleave

namespace StabCode

/-- Every independent copy retains the same distance guarantee. -/
theorem DistGE.copies (h : S.DistGE d) (κ : Type*) [Fintype κ] : (S.copies κ).DistGE d := by
  intro E he hw
  rw [toSymp_mem_hat_copies_iff]
  exact fun i => h _ ((mem_normalizer_copies_iff S κ).1 he i)
    ((weight_colSlice_le E i).trans_lt hw)

/-- Every check of one copy is protected by corresponding checks
on the other copies. Hence no nonzero syndrome period exists. -/
theorem errorSeed_copies (S : StabCode ι) (he : e < Fintype.card κ) :
    (S.copies κ).errorSeed {P | P.weight ≤ e} = S.copies κ := by
  classical
  apply errorSeed_eq_self_iff.2
  refine le_antisymm ?_ ((S.copies κ).dual_hat_le_errorPeriods _)
  intro v hv
  obtain ⟨E, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) v
  rw [← mem_normalizer_iff_toSymp, mem_normalizer_copies_iff]
  intro k P hp
  change Commute P (colSlice E k)
  by_cases hz : P.toSymp = 0
  · simp [Pauli.commute_iff, hz]
  rw [← commute_embedCol_iff, Pauli.commute_iff, form_comm]
  let A : κ → Set (ι × κ) := fun i => {a | a.2 = i}
  let G := fun i : κ => (embedCol i P).toSymp
  have hg (i) : G i ∈ (S.copies κ).hat := toSymp_mem_hat (embedCol_mem_copies S κ i hp)
  have hn (i) : G i ≠ 0 := by
    intro hi
    exact hz ((toSymp_colSlice_embedCol_same i P).symm.trans (toSymp_eq_zero_iff_colSlice.1 hi i))
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    fun _ _ hij => Set.disjoint_left.2 fun _ hi hj => hij (hi.symm.trans hj)
  have hc : e ≤ Fintype.card {i // i ≠ k} := by
    rw [Fintype.card_subtype_compl (fun i => i = k), Fintype.card_unique (α := {i // i = k})]
    omega
  have hh : G k ∈ ((S.copies κ).errorSeed {P | P.weight ≤ e}).hat := by
    refine mem_hat_errorSeed_of_disjoint (A := A k) ⟨hg k, embedCol_mem_supported P k⟩ hc
      (G := fun i => G i.val) (B := fun i => A i.val) (fun i => ⟨hg _, ?_⟩) (fun i => hn _)
      (fun i => embedCol_mem_supported P _) ?_
    · exact supported_mono (s := A i.val) (t := (A k)ᶜ)
        (fun _ h => Set.disjoint_left.1 (hd i.property) h) (embedCol_mem_supported P _)
    · exact fun _ _ hij => hd (mt Subtype.ext hij)
  rw [hat_errorSeed] at hh
  exact hh _ hv

end StabCode
