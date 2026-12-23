/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Graph
import FTQCLean.FT.AharonovBenOr.Computation.Press.Proof

/-!
# Checking both digit translations and the precise library clock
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
    {L : Synthesis W (a.gates V) w d} {z : Seam.Panel Y A B}
    {h : Definition20 (Target.alphabet W) W S q ℓ} {u : Net V J A B} {j : ℕ}

variable [Nonempty S] [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty E]

def emit (D : Transit.Backend Z g Y) (a : Adapter T (words X Q))
    (L : Synthesis W (a.gates V) w d) (k : ℕ) (u : Request V.Symbol) :=
  printed W.blank g a L Z.code.book Z.code.reader D.compiler k Z.code.period (factor w d) u

def pins (Z : Installation W S H) (X E : Ports) (w d k : ℕ) (u : Request V.Symbol) :=
  Fintype.card E * repetitions (G := V) S w d (k * Fintype.card X) Z.code.period
    (factor w d) u * Fintype.card X

theorem deployed {P : Implementation (Launch.symbols (a.gates V) W.blank)
      (Target.alphabet W).clocked s}
    (ht : P.Fits t w) (hd : Vacant D.compiler) (ho : z.rows.net.events.Nodup)
    (hi : Transit.OnHardware D a r (P.expand (Launch.first (a.gates V) J W.blank (grid A X)))
      (P.expand (Launch.rest W.blank (a.expand u))) z) :
    let b := t * Z.code.period ^ r
    Matches D a r (Fintype.card E * copiesPer S r b * Fintype.card X) z
      (expandFile D.compiler (body W.blank g a Z.code.book Z.code.reader r b
        (Fintype.card A) (Fintype.card B)
        (expandFile P (inputFile (a.gates V) W.blank (Fintype.card A * Fintype.card X)))
        (expandFile P (useFile (a.gates V) W.blank (Fintype.card A * Fintype.card X)
          (digitFile a V (normalize (encode u))))))) := by
  have hf := expand_file P
    (input_script W.blank (a.gates V) J ((natural_order A).blocks X))
  have hr := expand_file P (use_script W.blank (digit_file a (ordered_file u)))
  have hm := laid_out hf hr hd ho hi
  dsimp only at hm
  rwa [ht.ticks_expand, Launch.first_tick, Nat.one_mul, grid_card] at hm

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
