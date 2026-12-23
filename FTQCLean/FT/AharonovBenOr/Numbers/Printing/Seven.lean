/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Efficient
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.FieldChannel
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineMenu
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Symbols

/-!
# Theorem 7 on algebraic gates with a full timed circuit printer

Mixed source operations have finite algebraic Kraus presentations.
The alphabet names are fixed independently of the input description.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Script Target

theorem realizes_of_complete (hc : Complete H)
    (hp : ∀ {A B : Ports} (K : Device Q A B), K.IsTP → Program.AlgebraicKraus K →
      Generates H (bus Q A) (bus Q B) K.map) : Realizes H := by
  refine ⟨fun A ha => ?_, hp⟩
  obtain ⟨w, _, h⟩ := hc A A
  have h' := h.rest (lt_max_of_lt_left (Fintype.card_pos_iff.mpr ha))
  exact ⟨w, h'.elim id id⟩

theorem realizes_target {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Realizes (alphabet T) := by
  apply realizes_of_complete (complete T h)
  intro A B K hk he
  exact print_channel T (bus Q A) (bus Q B) h ha K hk he

theorem theorem7_algebraic [Finite G.Symbol] (hg : Source G)
    {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Efficient G (alphabet T) := by
  let := countable_target ha
  exact efficient hg (realizes_target h ha)

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame
attribute [local instance] PolynomialMachine.prime17

theorem realizes_field : Realizes (polynomialAlphabet 17) := by
  apply realizes_of_complete machine_complete
  intro A B K hk he
  exact PolynomialMachine.print_channel _ _ K hk he

theorem theorem7_installed {K : Alphabet (fieldPorts 17)} [Finite K.Symbol]
    (hk : Source K) : Efficient K (polynomialAlphabet 17) :=
  efficient hk realizes_field

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
