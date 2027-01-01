/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.Robust
import FTQCLean.Machine.Transport.Array.Extraction
import FTQCLean.Quantum.Channel.Control.InstrumentChoi

/-!
# Exact projective extraction passes the Choi test

An arbitrary many-to-one decoder of the physical record determines the conditional
maps by summing the appropriate outcomes and discarding the ancillary atoms.
The previous score is the sum of the Choi-line test probabilities of these very maps.
-/

open Matrix Finset KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype B] [DecidableEq B] {M : B → Pauli δ} {C : StabCode δ}
  {m : FlatCircuit A} {g f : δ ↪ A} {a : A → F2}

/-- Restriction by a classical record decoder is exactly the accepted-record map. -/
theorem dataFamily_restrict {J : Type} [DecidableEq J]
    (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (decode : (Fin m.numMeas → F2) → J) (s : J) :
    ((dataFamily m g f a univ).restrict fun i => decode i.1.val = s).map =
      (dataFamily m g f a (univ.filter fun r => decode r = s)).map := by
  let e : ((dataFamily m g f a univ).restrict fun i => decode i.1.val = s).Index ≃
      (dataFamily m g f a (univ.filter fun r => decode r = s)).Index :=
    { toFun := fun i => (⟨i.val.1.val, mem_filter.mpr ⟨i.val.1.property, i.property⟩⟩, i.val.2)
      invFun := fun i => ⟨(⟨i.1.val, (mem_filter.mp i.1.property).1⟩, i.2),
        (mem_filter.mp i.1.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact map_eq_of_equiv e fun _ => rfl

/-- For a report computed from the record alone, the score is specified entirely
by the conditional data maps. -/
theorem syndromeScore_eq (M : B → Pauli δ) (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (decode : (Fin m.numMeas → F2) → B → F2) :
    syndromeScore M m g f a (fun r _ => decode r) =
      ∑ s, lineTest (Pauli.syndromeSpace M s).projMatrix
        (dataFamily m g f a (univ.filter fun r => decode r = s)).map := by
  let K := dataFamily m g f a univ
  let r : K.Index → B → F2 := fun i => decode i.1.val
  let P := fun s => (Pauli.syndromeSpace M s).projMatrix
  change K.instrumentScore (P ∘ r) = _
  rw [instrumentScore_eq_sum_lineTest]
  exact sum_congr rfl fun s _ => congrArg (lineTest (P s)) (dataFamily_restrict m g f a decode s)

omit [DecidableEq B] in
/-- Any exact reported instrument has score one, also with redundant checks or
multiple raw records for a given syndrome. -/
theorem syndromeScore_of_exact (hM : C.IsGeneratedBy M)
    (decode : (Fin m.numMeas → F2) → B → F2)
    (hx : ∀ s ρ, (dataFamily m g f a (univ.filter fun r => decode r = s)).map ρ =
      (Pauli.syndromeSpace M s).projMatrix * ρ * (Pauli.syndromeSpace M s).projMatrix) :
    syndromeScore M m g f a (fun r _ => decode r) = 1 := by
  let K := dataFamily m g f a univ
  let r : K.Index → B → F2 := fun i => decode i.1.val
  let P := fun s => (Pauli.syndromeSpace M s).projMatrix
  classical
  refine instrumentScore_eq_one K r P ?_ ?_
  · simp only [P, Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self]
    exact ClusterChannels.sum_projMatrix_syndromeSpace hM.isHermitian hM.commute
  · intro s
    refine (dataFamily_restrict m g f a decode s).trans ?_
    ext1 ρ
    rw [KrausFamily.map_single, hx, show P s = (Pauli.syndromeSpace M s).projMatrix from rfl,
      Submodule.conjTranspose_projMatrix]

omit [Fintype B] [DecidableEq B] in
/-- Specialization to the complete extraction property of the array compiler. -/
theorem Extracts.score_one [Finite B] (hx : Extracts M m g f a) (hM : C.IsGeneratedBy M) :
    ∃ e : (Fin m.numMeas → F2) ≃ (B → F2),
      syndromeScore M m g f a (fun r _ => e r) = 1 := by
  let _ := Fintype.ofFinite B
  obtain ⟨e, he⟩ := hx
  refine ⟨e, syndromeScore_of_exact hM e ?_⟩
  intro s ρ
  have ht : (univ.filter fun r => e r = s) = {e.symm s} := by
    ext r
    simp [Equiv.eq_symm_apply]
  rw [ht, he, sum_singleton, Equiv.apply_symm_apply]

end AtomArray.Transport
