/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.ComputableLibrary
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.ComputableCountable

/-!
# Theorem 7 from bit algorithms for fixed source and target entries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script Program Target

theorem poly_alphabet {W : SetUp Q} (h : PolySet W.letters) :
    Countable (alphabet W).Symbol :=
  countable_instructions (countable_entries countable_numbers h)

theorem theorem7_polytime [Finite G.Symbol] (hg : PolySource G)
    {W : SetUp Q} (hw : W.Valid) (hp : PolySet W.letters) :
    Efficient G (alphabet W) := by
  let := poly_alphabet hp
  have gen {A B : Ports} (K : Device Q A B) (hk : K.IsTP) (h : PolyKraus K) :
      Generates (alphabet W) (bus Q A) (bus Q B) K.map :=
    print_poly_channel W _ _ hw hp K hk h
  obtain ⟨_, _, h, ⟨R⟩⟩ := bank_poly hg (complete W hw) gen
  exact R.efficient h

theorem theorem7_universal_polytime {K W : SetUp Q}
    (hk : K.Valid) (hf : K.letters.Finite) (ha : PolySet K.letters)
    (hw : W.Valid) (hb : PolySet W.letters) :
    Efficient (source K) (alphabet W) := by
  let := source_finite hf
  exact theorem7_polytime (source_poly hk ha) hw hb

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
