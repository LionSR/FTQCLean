/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMRawAlphabet

/-! Regressions for padding adaptive native SUM histories. -/

open FTQCLean.AharonovBenOr.NativeSUMRawAlphabet
open scoped BigOperators Matrix

noncomputable section

private def yes : Unit ↪ Bool :=
  ⟨fun _ => true, fun _ _ _ => Subsingleton.elim _ _⟩

private def no : Unit ↪ Bool :=
  ⟨fun _ => false, fun _ _ _ => Subsingleton.elim _ _⟩

example : pad yes (fun _ => (7 : ℤ)) true = 7 :=
  pad_hit yes _ ()

example : pad yes (fun _ => (7 : ℤ)) false = 0 :=
  pad_miss yes _ (by simp [yes])

/-- Identical native amplitudes need not be close with distinguishable
raw labels. Forgetting the record would hide the difference. -/
example : (∑ o : Bool, |pad yes (fun _ => (1 : ℤ)) o - pad no (fun _ => 1) o|) = 2 := by
  have h₁ : pad yes (fun _ => (1 : ℤ)) true = 1 := pad_hit yes _ ()
  have h₂ : pad yes (fun _ => (1 : ℤ)) false = 0 := pad_miss yes _ (by simp [yes])
  have h₃ : pad no (fun _ => (1 : ℤ)) false = 1 := pad_hit no _ ()
  have h₄ : pad no (fun _ => (1 : ℤ)) true = 0 := pad_miss no _ (by simp [no])
  simp [h₁, h₂, h₃, h₄]

example (L : Unit → Unit → ℤ) (K : Unit → ℤ) (u v : Bool) :
    pad (bindEmbedding yes (fun _ => no)) (fun x => L x.1 x.2 * K x.1) (u, v) =
      paddedTail yes (fun _ => no) L (fun _ => 3) u v * pad yes K u :=
  pad_bind yes _ K L _ u v

example (L : Unit → Unit → ℤ) :
    paddedTail yes (fun _ => no) L (fun _ => 9) false true = 9 := by
  have h : ¬ ∃ i, yes i = false := by simp [yes]
  simp [paddedTail, h]

example : (∑ t : Bool, (identityTail (A := Fin 2) false t)ᴴ *
    identityTail false t) = 1 := identityTail_complete false
