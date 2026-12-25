/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterRecordedRates

/-! # Waiting on the same 49 candidate wires before a consumer

The length of the handoff interval is a schedule parameter. At every tick
each surviving leaf has a native signed idle and its own physical address.
The accumulated frame multiplies the actual incoming Pauli in clock order. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

abbrev Holds (n : ℕ) := Fin n → Labels
abbrev HoldPaths {n : ℕ} (l : Holds n) := ∀ k, FinishPath .bit (l k)

theorem wait_matrix (l : Labels) (p : FinishPath .bit l) : finalRows .bit l p = leaves l := by
  apply congrArg piKronecker
  funext j
  generalize p j = q
  unfold finish at q ⊢
  rw [Layer.kraus_ofOnsite]
  change piKronecker (fun i => Bare.matrix (l j i) * (1 : Matrix F2 F2 ℂ)) = _
  simp

def held {n : ℕ} (l : Holds n) (E : Frames) : Frames :=
  (List.finRange n).foldl (fun F k => words (l k)*F) E

noncomputable def waitRun {n : ℕ} (l : Holds n) (p : HoldPaths l) (v : Vector) : Vector :=
  (List.finRange n).foldl (fun d k => finalRows .bit (l k) (p k) *ᵥ d) v

theorem wait_transfer {n : ℕ} (l : Holds n) (p : HoldPaths l) (c : ℂ) (E : Frames) (v : Vector) :
    waitRun l p (c • applyFrames E v) = c • applyFrames (held l E) v := by
  have run (ks : List (Fin n)) (F : Frames) :
      ks.foldl (fun d k => finalRows .bit (l k) (p k) *ᵥ d) (c • applyFrames F v) =
        c • applyFrames (ks.foldl (fun G k => words (l k)*G) F) v := by
    induction ks generalizing F with
    | nil => rfl
    | cons k rest ih =>
      rw [List.foldl_cons,List.foldl_cons,wait_matrix,leaves_eq,mulVec_smul,frames_matrix,
        frames_mul]
      exact ih _
  exact run _ E

theorem held_support {n : ℕ} (l : Holds n) (E : Frames) (S : Finset Wire)
    (input : Supported E S) (atWait : ∀ k j i, l k j i ≠ 1 → i ∈ S) : Supported (held l E) S := by
  have fold (ks : List (Fin n)) (F : Frames) (hf : Supported F S) :
      Supported (ks.foldl (fun G k => words (l k)*G) F) S := by
    induction ks generalizing F with
    | nil => exact hf
    | cons k rest ih => exact ih _ (mul_supported (sources (atWait k)) hf)
  exact fold _ E input

end Steane713.Ancilla.Preparation.Outer.Resident
