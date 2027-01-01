/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.HiddenChecks
import FTQCLean.Machine.Transport.Dephasing.HistoryMass

/-!
# Conditioning on a public word

The trace of an exact-word branch is the Born probability of that word
even when the final data carriers and corrections depend on the word.
Its normalized output still has all the missing syndrome bits jointly
fair. Statements below use unnormalized mass to include impossible words.
-/

open Finset Matrix Module Pauli FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

/-- Pauli correction and the complementary readout preserve the probability
of the selected record. -/
theorem atWord_effect (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (s : List F2) :
    (atWord m g f a F s).adjoint.map 1 =
      (m.recordEffect s).submatrix (fill g a) (fill g a) := by
  rw [atWord, adjoint_unframe_one, ← compress_initAncilla, recordEffect_eq]
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  rw [← KrausFamily.trace_map_mul, dataFamily_map, trace_discard_mul, placeData_one,
    Matrix.mul_one, Matrix.trace_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Matrix.trace_mul_comm _ (m.branchOp r)ᴴ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (initAncilla g a)ᴴ, Matrix.trace_mul_comm _ (initAncilla g a)ᴴ,
    Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

namespace MaskedLayer

theorem atWord_visible (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (s : List F2) :
    VisibleOutput L f (fun m => atWord m g f a F s) x (recordMass L (fill g a x) s) := by
  constructor
  · simp only [atWord_effect, Matrix.submatrix_apply, recordMass]
  intro P hp
  refine atWord_eq_zero L g f a F x s ?_
  exact fun u ⟨w, ⟨hw, he⟩, hu⟩ h => hp ⟨u, w, h, hu, hw, he⟩

/-- Every missing stabilizer bit costs a factor two in the conditional
probability of passing the code-space test. -/
theorem VisibleOutput.projector {L : List (MaskedLayer A)} {f : δ ↪ A}
    {K : FlatCircuit A → KrausFamily I (δ → F2)} {x : I} {q : ℝ}
    (hK : VisibleOutput L f K x q) (C : StabCode δ) :
    let t := C.rank - finrank F2 (checks L f C)
    2 ^ t * mix L (fun m => ((K m).adjoint.map C.projector x x).re) ≤ q := by
  classical
  intro t
  obtain ⟨G, hG⟩ := C.exists_isBasis
  obtain ⟨J, hc, hf⟩ := fair_marginal L f hG.isGeneratedBy
  have ht : t = J.card := by unfold t; omega
  rw [ht]
  refine le_trans ?_ (hf hK 0).le
  refine mul_le_mul_of_nonneg_left (mix_le L _ _ fun m _ => ?_) (by positivity)
  rw [C.projector_eq_projMatrix, ← hG.isGeneratedBy.syndromeSpace_zero,
    ← syndromeLaw_eq, ← (K m).syndromeLaw_marginal hG.isGeneratedBy x J]
  exact single_le_sum (f := (K m).syndromeLaw G x)
    (fun _ _ => (K m).syndromeLaw_nonneg ..) (mem_filter.mpr ⟨mem_univ _, rfl⟩)

end MaskedLayer

end AtomArray.Transport
