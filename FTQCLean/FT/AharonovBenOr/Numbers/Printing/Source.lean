/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Seven
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.SourceWidth

/-!
# The mixed and unitary source alphabets from Definition 19
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Target Program

theorem load_algebraic (x : Wire A Q) : Algebraic (loadWord (Q := Q) (A := A) x) := by
  intro i j
  rw [loadWord, Matrix.of_apply]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem trace_algebraic (Q A : Ports) : AlgebraicKraus (traceWord Q A) := by
  intro i j k
  simp only [traceWord, Matrix.of_apply]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem instruction_algebraic {T : SetUp Q} (ha : AlgebraicSet T.letters)
    (i : Instruction T) : AlgebraicKraus i.operation := by
  cases i with
  | apply u => exact fun _ => ha u.val u.property
  | wait => exact fun _ => Algebraic.one _
  | fresh => exact fun _ => load_algebraic (A := one) (Q := Q) (fun _ => T.blank)
  | discard => exact trace_algebraic _ _

theorem source_valid {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Source (source T) := fun g =>
  ⟨(source_bounded h g).1, instruction_algebraic ha (sourceLetter T g)⟩

theorem complete_valid {T : SetUp Q} (h : T.Valid) (ha : AlgebraicSet T.letters) :
    Source (alphabet T) := by
  have ht := h.fan_in
  have hn : 0 < Fintype.card T.arity := Fintype.card_pos
  intro g
  refine ⟨?_, instruction_algebraic ha g⟩
  change 0 < arity (Instruction.input g) (Instruction.output g)
  cases g with
  | apply => exact lt_max_of_lt_left hn
  | wait | fresh | discard =>
    simp only [Instruction.input, Instruction.output]
    decide

theorem source_finite {T : SetUp Q} (h : T.letters.Finite) : Finite (source T).Symbol := by
  let := h.fintype
  exact inferInstanceAs (Finite (Option T.letters))

theorem theorem7_universal {K W : SetUp Q}
    (hk : K.Valid) (hf : K.letters.Finite) (ha : AlgebraicSet K.letters)
    (hw : W.Valid) (hb : AlgebraicSet W.letters) :
    Efficient (source K) (alphabet W) := by
  let := source_finite hf
  exact theorem7_algebraic (source_valid hk ha) hw hb

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
