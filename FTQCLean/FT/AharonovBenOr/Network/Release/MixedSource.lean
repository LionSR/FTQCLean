/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Release.Discard
import FTQCLean.FT.AharonovBenOr.Network.Response.Retained

/-!
# An actual discard is not a single-line source

Keeping an unobserved output is necessary for the pure-source proof
to cover circuits with mixed intermediates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

theorem trace_not_line (x y : Wire A Q) (h : x ≠ y) : ¬ SingleLine (traceWord Q A) := by
  rintro ⟨T, ht⟩
  obtain ⟨a, ha⟩ := ht x
  obtain ⟨b, hb⟩ := ht y
  let e : Wire start Q := fun z => Empty.elim z
  have aa := congrArg (fun M : Act Q start A => M e x) ha
  have ba := congrArg (fun M : Act Q start A => M e x) hb
  have bb := congrArg (fun M : Act Q start A => M e y) hb
  simp only [traceWord, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ite_eq_right h.symm] at aa ba bb
  rcases mul_eq_zero.mp ba.symm with h₁ | h₂
  · rw [h₁, zero_mul] at bb
    exact one_ne_zero bb
  rw [h₂, mul_zero] at aa
  exact one_ne_zero aa

end

end FTQCLean.AharonovBenOr.LevelReduction
