/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialGates
import FTQCLean.FT.AharonovBenOr.Network.Release.Discard

/-!
# The remaining polynomial gate devices of §4.2

The three-letter variant is used. Each Fourier order is nonzero.
Loading a blank and removing a wire are physical vertices. The
field part includes an explicit wait and both subtraction conventions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Dq" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Dq ℂ
local notation "Rows" => Matrix Dq W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open ReversibleArithmetic

abbrev three : Ports := side two one

def tripleBasis (p : ℕ) [Fact p.Prime] :
    LevelReduction.Wire three (fieldPorts p) ≃ ((ZMod p × ZMod p) × ZMod p) :=
  (LevelReduction.split two one (fieldPorts p)).trans
    ((twoBasis (fieldPorts p)).prodCongr (oneBasis (fieldPorts p)))

def productShift (p : ℕ) [Fact p.Prime] : Equiv.Perm (LevelReduction.Wire three (fieldPorts p)) :=
  (tripleBasis p).trans ((controlledAdd (fun x : ZMod p × ZMod p => x.1 * x.2)).trans
    (tripleBasis p).symm)

def rotation (a : Dqˣ) : Act Σp one one :=
  (show Mat Σp Σp from weightedFourier p a).submatrix (oneBasis Σp) (oneBasis Σp)

theorem rotation_tp (a : Dqˣ) : (KrausFamily.single (rotation a)).IsTP := by
  have h : (show Mat Σp Σp from weightedFourier p a)ᴴ *
      (show Mat Σp Σp from weightedFourier p a) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p a)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, rotation,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    h, Matrix.submatrix_one_equiv]

theorem product_tp (p : ℕ) [Fact p.Prime] :
    (KrausFamily.single (forwardMatrix (productShift p))).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, forward_gram]

inductive Extra (p : ℕ)
  | fourier (a : (ZMod p)ˣ)
  | toffoli
  | blank
  | discard

namespace Extra

def input : Extra p → Ports
  | .fourier _ => one
  | .toffoli => three
  | .blank => LevelReduction.start
  | .discard => one

def output : Extra p → Ports
  | .fourier _ => one
  | .toffoli => three
  | .blank => one
  | .discard => LevelReduction.start

def operation : (g : Extra p) → Device Σp g.input g.output
  | .fourier a => KrausFamily.single (rotation a)
  | .toffoli => KrausFamily.single (forwardMatrix (productShift p))
  | .blank => KrausFamily.single (loadWord (A := one) (Q := Σp) (fun _ => (0 : Dq)))
  | .discard => traceWord Σp one

theorem tp : ∀ g : Extra p, g.operation.IsTP
  | .fourier a => rotation_tp a
  | .toffoli => product_tp p
  | .blank => loadWord_tp (A := one) (Q := Σp) (fun _ => (0 : Dq))
  | .discard => traceWord_tp Σp one

def alphabet (p : ℕ) [Fact p.Prime] : Alphabet (fieldPorts p) :=
  ⟨Extra p, input, output, operation, tp⟩

end Extra

abbrev polynomialAlphabet (p : ℕ) [Fact p.Prime] : Alphabet (fieldPorts p) :=
  FieldGate.extend (Extra.alphabet p)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
