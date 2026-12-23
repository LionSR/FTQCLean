/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Report
import FTQCLean.FT.AharonovBenOr.Computation.Press.Processor

/-!
# Decoding the actual word read on the target hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Seam Press

variable {V Y : Alphabet T} {g : Adapter Q (words E T)} {a : Adapter T (words X Q)}
    {Z : Installation W S H} {D : Transit.Backend Z g Y}
    [Nonempty S] [Nonempty X] [Nonempty E]

def decode (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (zero : T) (r : ℕ) (u : List T) : List T :=
  groups X a.report W.blank ((groups S Z.code.reader.vote W.blank)^[r]
    (groups E g.report zero u))

theorem decode_word (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (zero : T) (r : ℕ)
    (u : Wire (grid (region S r (grid B X)) E) T) :
    decode g a Z zero r (symbols (hardware_order X S E r B) u) =
      letters (decodePins g a Z r B u) := by
  let h := (natural_order B).blocks X
  have hh := digit_word g zero (h.region S r) u
  have hf := ballot_word Z.code.reader W.blank r h (g.read u)
  have he := digit_word a W.blank (natural_order B)
    (Z.code.reader.ballot r (grid B X) (g.read u))
  change groups X a.report W.blank ((groups S Z.code.reader.vote W.blank)^[r]
    (groups E g.report zero (symbols ((h.region S r).blocks E) u))) = _
  rw [hh, hf]
  exact he

theorem decode_fast {I : Type} {b : I → Bits} {j : I → ℕ} {u : I → List T}
    (g : Adapter Q (words E T)) (a : Adapter T (words X Q))
    (Z : Installation W S H) (zero : T)
    (hu : Fast b (lists (letterCode T)) u) (hj : Fast b unary j) :
    Fast b (lists (letterCode T)) (fun d => decode g a Z zero (j d) (u d)) := by
  let e := Fintype.equivFin Q
  have hf := (groups_fast E (symbol_tests (Fintype.equivFin T)) (symbol e)
    g.report zero).comp hu
  have hr := ballot_fast Z.code.reader W.blank e hf hj
  exact (groups_fast X (symbol_tests e) (letterCode T) a.report W.blank).comp hr

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
