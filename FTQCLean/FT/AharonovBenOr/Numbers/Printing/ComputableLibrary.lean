/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Source

/-!
# Synchronizing a finite menu of polynomial-time Kraus maps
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

def PolySource (G : Alphabet Q) :=
  ∀ g, 0 < arity (G.input g) (G.output g) ∧ PolyKraus (G.gate g)

theorem Source.poly (h : Source G) : PolySource G :=
  fun g => ⟨(h g).1, (h g).2.poly⟩

theorem source_poly {W : SetUp Q} (h : W.Valid) (hp : PolySet W.letters) :
    PolySource (source W) := by
  intro g
  refine ⟨(source_bounded h g).1, ?_⟩
  change PolyKraus (Instruction.operation (sourceLetter W g))
  cases g with
  | none => exact fun _ => (Algebraic.one _).polynomial
  | some u => exact fun _ => hp _ u.property

theorem bank_poly [Finite G.Symbol] (hg : PolySource G) (hc : Complete H)
    (gen : ∀ {A B : Ports} (K : Device Q A B), K.IsTP → PolyKraus K →
      Generates H (bus Q A) (bus Q B) K.map) :
    ∃ w d, 0 < w ∧ Nonempty (Bank G H w d) := by
  apply bank_of_choices (fun g => (hg g).1)
  intro g
  apply choice_of_generation (hg g).1 _ (gen _ (G.complete g) (hg g).2)
  intro A ha
  obtain ⟨w, _, h⟩ := hc A A
  have h' := h.rest (lt_max_of_lt_left (Fintype.card_pos_iff.mpr ha))
  exact ⟨w, h'.elim id id⟩

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame
attribute [local instance] PolynomialMachine.prime17

theorem installed_poly_bank {K : Alphabet (fieldPorts 17)} [Finite K.Symbol]
    (hk : PolySource K) :
    ∃ w d, 0 < w ∧ Nonempty (Bank K (polynomialAlphabet 17) w d) := by
  apply bank_poly hk machine_complete
  intro A B T ht hp
  exact PolynomialMachine.print_poly_channel _ _ T ht hp

theorem theorem7_installed_polytime {K : Alphabet (fieldPorts 17)} [Finite K.Symbol]
    (hk : PolySource K) : Efficient K (polynomialAlphabet 17) := by
  obtain ⟨_, _, hw, ⟨R⟩⟩ := installed_poly_bank hk
  exact R.efficient hw

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
