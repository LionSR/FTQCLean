/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterCode

/-! # Physical post-gate Paulis through a noisy outer Steane encoder

Each of the nine scheduled layers contains seven two-wire CNOTs and 35
one-wire spectator waits. Both endpoints of a pair gate can change at its
one physical address. Each signed insertion is evaluated after its gate. -/

open Matrix Finset Steane713.Ancilla.Preparation.Nested Steane713.Syndrome

namespace Steane713.Ancilla.Preparation.Outer

abbrev Labels := Wire → BareRead.Bank
abbrev Clocks := Fin 9 → Labels

def words (l : Labels) : Frames := fun j => BareRead.whole (l j)

noncomputable def leaves (l : Labels) :=
  piKronecker fun j => piKronecker fun i => Bare.matrix (l j i)

theorem leaves_eq (l : Labels) : leaves l = frameMatrix (words l) := by
  simp only [leaves,BareRead.signed_matrix,frameMatrix,words]

theorem frames_mul (E F : Frames) (v : Vector) :
    applyFrames E (applyFrames F v) = applyFrames (E*F) v := by
  simp only [← frames_matrix,mulVec_mulVec,frameMatrix,piKronecker_mul,map_mul,Pi.mul_apply]

theorem frames_smul (E : Frames) (c : ℂ) (v : Vector) :
    applyFrames E (c • v) = c • applyFrames E v := by
  simp only [← frames_matrix,mulVec_smul]

@[simp] theorem frames_one (v : Vector) : applyFrames 1 v = v := by
  simp [← frames_matrix,frameMatrix]

def ticks := List.finRange 9

theorem schedule_eq : ticks.map outerPair = encoderGates := by decide +kernel

noncomputable def runEncoder (l : Clocks) (v : Vector) :=
  ticks.foldl (fun d k => leaves (l k) *ᵥ step (outerPair k) d) v

def added (l : Clocks) := ticks.foldl (fun E k => words (l k) * moved (outerPair k) E) 1

theorem encoder_run (l : Clocks) (v : Vector) :
    runEncoder l v = applyFrames (added l) (outer v) := by
  have fold (ks : List (Fin 9)) (E : Frames) (d : Vector) :
      ks.foldl (fun w k => leaves (l k) *ᵥ step (outerPair k) w) (applyFrames E d) =
        applyFrames (ks.foldl (fun F k => words (l k) * moved (outerPair k) F) E)
          ((ks.map outerPair).foldl (fun w g => step g w) d) := by
    induction ks generalizing E d with
    | nil => rfl
    | cons k ks ih =>
      have ne := cnots_distinct (outerPair k) (by
        rw [← schedule_eq]
        exact List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩)
      simp only [List.foldl_cons,List.map_cons]
      rw [conjugate_step _ ne,leaves_eq (l k),frames_matrix,frames_mul]
      exact ih _ _
  simpa only [frames_one,schedule_eq,runEncoder,added,outer] using fold ticks 1 v

def encodedFrame (v : Batch) (l : Clocks) := added l * transported (inputFrames v)

/-- Native reset indices and verifier records remain in the scalar, for
every lower history, including a rejected batch. -/
theorem prepared (v : Batch) (l : Clocks) (p : Path v) (d : Old → ℂ) :
    runEncoder l (resetRows v p *ᵥ d) = (d (old v p) * amplitude v (reports v p)) •
      applyFrames (encodedFrame v l) zero := by
  rw [encoder_run,signed_twice,frames_smul,frames_mul]
  rfl

end Steane713.Ancilla.Preparation.Outer
