/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Protected
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Precision

/-!
# A complete physical file from two ordered segments of one synthesis library
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector

variable (x : Q) (D : Bank (Launch.symbols G x) K w d)
    (P : Book K S m) (R : Reader K S m)
    (Y : Implementation (menu K x) H s)

def size (k : ℕ) (u : Request G.Symbol) := Launch.volume k (count u.2)

def paper (k period c : ℕ) (u : Request G.Symbol) :=
  let v := size (G := G) k u
  let j := localPrecision c u.1.1 v
  let r := rounds c u.1.1 v
  let t := clock w d j * period ^ r
  let l := expandFile (D.impl j) (inputFile G x u.1.2.1)
  let a := expandFile (D.impl j) (useFile G x u.1.2.1 (normalize u.2))
  body P R x r t u.1.2.1 u.1.2.2 l a

def printed (k period c : ℕ) (u : Request G.Symbol) :=
  expandFile Y (paper x D P R k period c u)

def repetitions (S : Ports) (w d k period c : ℕ) (u : Request G.Symbol) :=
  let v := size (G := G) k u
  let j := localPrecision c u.1.1 v
  let r := rounds c u.1.1 v
  copiesPer S r (clock w d j * period ^ r)

theorem finite_symbols (G : Alphabet Q) [Finite G.Symbol] (x : Q) :
    Finite (Launch.symbols G x).Symbol :=
  inferInstanceAs (Finite (G.Symbol ⊕ Bool))

theorem size_fast_at (k : ℕ) (a : G.Symbol → Bits) :
    Fast (input a) unary (size (G := G) k) :=
  Fast₂.mul.comp ((count_fast a).comp Fast.snd) (Fast.const (Launch.multiple k))

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
