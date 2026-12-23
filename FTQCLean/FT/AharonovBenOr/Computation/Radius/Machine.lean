/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Compiler
import FTQCLean.FT.AharonovBenOr.Computation.Run.NativeLibrary

/-!
# Selecting the supplied unit or larger-spread procedures
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

def radiusPlan (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q) :
    {D : NativeCompiler W S 1 // D.Compatible h ℓ} := by
  by_cases hl : ℓ = 1
  · subst ℓ
    have hu : 2 * 1 ≤ q := hq
    exact ⟨_, h.native_compatible hf hu⟩
  have hw : 1 < ℓ := by have := h.positive; omega
  exact ⟨_, h.wide_compatible hf hw hq⟩

variable (hf : W.letters.Finite) (hq : (ℓ + 1) * ℓ ≤ q)

def machine : NativeCompiler W S 1 := (h.radiusPlan hf hq).val

theorem machine_fits : (h.machine hf hq).Compatible h ℓ := (h.radiusPlan hf hq).property

theorem margin_radius (hq : (ℓ + 1) * ℓ ≤ q) (hl : 0 < ℓ) : ℓ + 1 ≤ q :=
  (Nat.le_mul_of_pos_right _ hl).trans hq

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
