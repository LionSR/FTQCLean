/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.Transport

/-! # One lower preparation fault in an accepted two-level zero encoder

Seven native reset factories supply seven inner blocks. The outer network
has the nine ideal transversal pair layers proved in `physical_step`. On a
surviving accepted branch one lower fault can spread across blocks, always
on the same inner wire. The fixed inner syndrome representatives therefore
remove every noncentral output Pauli. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.FactoryHistory Steane713.Syndrome
open Steane713.Syndrome.Extraction

namespace Steane713.Ancilla.Preparation.Nested

def inputFrames (v : Batch) : Frames := fun j => frame (axis j) (v j)

theorem signed_twice (v : Batch) (p : Path v) (d : Old → ℂ) :
    outer (resetRows v p *ᵥ d) = (d (old v p) * amplitude v (reports v p)) •
      applyFrames (transported (inputFrames v)) (BareRead.Nested.encodeTwice.col 0) := by
  have input : (fun u : Words => ∏ j, act (frame (axis j) (v j)) (ideal (axis j)) (u j)) =
      applyFrames (inputFrames v) (fun u => ∏ j, ideal (axis j) (u j)) := by
    funext u
    have row (P : Pauli Wire) (w : Ket) (x : Word) :
        act P w x = coefficient P x * w (x-P.x) := measured_pauli .bit P w x
    simp only [row,prod_mul_distrib,applyFrames,inputFrames]
  rw [branch,input,outer_frames,twice_zero]

theorem empty_seed {v : Seed} (empty : v.path = ∅) : v = clean := by
  have no {s : Site} : s ∉ v.path := by simp [empty]
  have hist := eq_zero_of_empty (h := v.history) (eq_empty_iff_forall_notMem.mpr
    (fun _ h => no (inl_mem_disjSum.mpr h)))
  have finish : v.finish = 1 := by
    funext j
    by_contra ne
    exact no (inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,ne⟩))
  cases v
  congr

private theorem seed_support (v : Batch) (Φ : Finset (Wire × Site))
    (inside : ∀ j s, s ∈ (v j).path → (j, s) ∈ Φ) (one : Φ.card ≤ 1)
    (ok : ∀ j, accepts (verifierFrame (v j).history).x = true) :
    ∃ S : Finset Wire, S.card ≤ 1 ∧ ∀ j, (inputFrames v j).support ⊆ S := by
  have empty (j : Wire) (h : (v j).path = ∅) : (inputFrames v j).support = ∅ := by
    rw [inputFrames,empty_seed h,clean_frame]
    decide +kernel
  by_cases any : ∃ j, (v j).path.Nonempty
  · obtain ⟨j,s,hs⟩ := any
    have few : (v j).path.card ≤ 1 := card_le_one_iff.mpr fun ht hu =>
      congrArg Prod.snd (card_le_one_iff.mp one (inside j _ ht) (inside j _ hu))
    refine ⟨(inputFrames v j).support,accepted_small _ _ few (ok j),fun k => ?_⟩
    by_cases eq : k = j
    · simp [eq]
    · have off : (v k).path = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
        eq (congrArg Prod.fst (card_le_one_iff.mp one (inside k t ht) (inside j s hs)))
      simp [empty k off]
  · refine ⟨∅,by simp,fun j => ?_⟩
    rw [empty j (not_nonempty_iff_eq_empty.mp (fun h => any ⟨j,h⟩))]

/-- The support certificate belongs to the very same signed frame in
`signed_twice`. There is no additional decoder, swap or postselection gate. -/
theorem accepted_one (v : Batch) (m : Words) (Φ : Finset (Wire × Site))
    (inside : ∀ j s, s ∈ (v j).path → (j, s) ∈ Φ) (one : Φ.card ≤ 1)
    (nz : amplitude v m ≠ 0) (ok : accepted m = true) :
    ∃ S : Finset Wire, S.card ≤ 1 ∧ ∀ j, let P := transported (inputFrames v) j
      P.support ⊆ S ∧ (normal P).val = Pauli.scalar P.phase := by
  rw [actual_flag nz] at ok
  have all : ∀ j, accepts (verifierFrame (v j).history).x = true := by
    simpa [accepted] using ok
  obtain ⟨S,size,sub⟩ := seed_support v Φ inside one all
  refine ⟨S,size,fun j => ?_⟩
  have bound := transported_support (inputFrames v) S sub j
  exact ⟨bound,small_normal ((card_le_card bound).trans size)⟩

end Steane713.Ancilla.Preparation.Nested
