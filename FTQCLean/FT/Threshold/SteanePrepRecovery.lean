/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepConcatenated

/-! # Syndrome-frame comparison on the accepted 49-wire output

The canonical Hamming representative for each of the seven measured sectors
specifies a mathematical recovery on that block. Its action on the actual
preparation output is the undisturbed twice-encoded ket with the original
branch amplitude and all seven central phases. -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.Extraction
open Steane713.Syndrome.HadamardRect

namespace Steane713.Ancilla.Preparation.Nested

noncomputable def frameMatrix (E : Frames) := piKronecker fun j => Pauli.toMatrix (E j)

theorem frames_matrix (E : Frames) (v : Vector) : frameMatrix E *ᵥ v = applyFrames E v := by
  funext u
  let pre : Words := fun j => u j - (E j).x
  have localRow (P : Pauli Wire) (t x : Word) : Pauli.toMatrix P t x =
      if x = t-P.x then coefficient P t else 0 := by
    have eq : t = x+P.x ↔ x = t-P.x := ⟨fun h => (sub_eq_iff_eq_add.mpr h).symm,
      fun h => sub_eq_iff_eq_add.mp h.symm⟩
    by_cases h : x = t-P.x <;> simp [Pauli.toMatrix_apply,coefficient,eq,h]
  have row (x : Words) : frameMatrix E u x =
      if x = pre then ∏ j, coefficient (E j) (u j) else 0 := by
    simp only [frameMatrix,piKronecker_apply,localRow,Fintype.prod_ite_zero,
      funext_iff (f := x) (g := pre),pre]
    congr
  simp [mulVec,dotProduct,row,ite_mul,applyFrames,pre]

def recovery (s : Wire → Sector) : Frames := fun j => (representative (s j))⁻¹

theorem recover_frames (E : Frames) (v : Vector)
    (small : ∀ j, (normal (E j)).val = Pauli.scalar (E j).phase) :
    frameMatrix (recovery fun j => syndromeOf (E j)) *ᵥ applyFrames E v =
      (∏ j, Pauli.phaseChar (E j).phase) • v := by
  rw [← frames_matrix,mulVec_mulVec,frameMatrix,frameMatrix,piKronecker_mul]
  have localEq (j : Wire) := congrArg Pauli.toMatrix (small j)
  change ∀ j, Pauli.toMatrix ((representative (syndromeOf (E j)))⁻¹ * E j) = _ at localEq
  simp only [map_mul,Pauli.toMatrix_scalar,← Pauli.phaseChar_apply] at localEq
  simp only [recovery,localEq]
  have mat : (piKronecker fun j => Pauli.phaseChar (E j).phase • (1 : Matrix Word Word ℂ)) =
      (∏ j, Pauli.phaseChar (E j).phase) • (1 : Matrix Words Words ℂ) := by
    ext x y
    simp only [piKronecker_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]
    exact congrArg (_ * ·) (congrFun (congrFun (piKronecker_one (ι := fun _ : Wire => Word)) x) y)
  rw [mat,Matrix.smul_mulVec,one_mulVec]

/-- Fixed-sector recovery is a comparison on the output, with no extra
physical gate in the factory schedule. -/
theorem recovered_twice (v : Batch) (p : Path v) (d : Old → ℂ) (Φ : Finset (Wire × Site))
    (inside : ∀ j s, s ∈ (v j).path → (j, s) ∈ Φ) (one : Φ.card ≤ 1)
    (ok : accepted (reports v p) = true) :
    let E := transported (inputFrames v)
    frameMatrix (recovery fun j => syndromeOf (E j)) *ᵥ outer (resetRows v p *ᵥ d) =
      (d (old v p) * amplitude v (reports v p) * ∏ j, Pauli.phaseChar (E j).phase) •
        BareRead.Nested.encodeTwice.col 0 := by
  dsimp only
  rw [signed_twice,mulVec_smul]
  by_cases hz : amplitude v (reports v p) = 0
  · simp [hz]
  · obtain ⟨_,_,sub⟩ := accepted_one v _ Φ inside one hz ok
    rw [recover_frames _ _ (fun j => (sub j).2),smul_smul]

end Steane713.Ancilla.Preparation.Nested
