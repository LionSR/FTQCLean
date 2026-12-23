/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialRule
import FTQCLean.FT.AharonovBenOr.Network.Induction.Monomial
import FTQCLean.FT.AharonovBenOr.Network.Induction.Primitive

/-!
# The finite field gates of Lemma 1

These are one- or two-letter devices, with logical and physical
symbols distinguished by the arguments to the two phase gates.
Nonzero multipliers carry their inverse. The extra identity symbol
is a one-letter physical wait.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open ReversibleArithmetic

def width : Bool → Ports
  | false => one
  | true => two

inductive FieldGate (p : ℕ) : Bool → Type
  | idle : FieldGate p false
  | shift (a : ZMod p) : FieldGate p false
  | scale (a : (ZMod p)ˣ) : FieldGate p false
  | plus : FieldGate p true
  | minus : FieldGate p true
  | reflect : FieldGate p true
  | swap : FieldGate p true
  | phase (a : ZMod p) : FieldGate p false
  | coupled (a : ZMod p) : FieldGate p true

namespace FieldGate

variable {b : Bool}

def onOne (e : Equiv.Perm Q) : Equiv.Perm (LevelReduction.Wire one Σp) :=
  (oneBasis Σp).trans (e.trans (oneBasis Σp).symm)

def onTwo (e : Equiv.Perm Log) : Equiv.Perm (LevelReduction.Wire two Σp) :=
  (twoBasis Σp).trans (e.trans (twoBasis Σp).symm)

def adder (p : ℕ) [Fact p.Prime] := onTwo (controlledAdd (id : ZMod p → ZMod p))

def letter (a : Σp) : Q := a

/-- The map printed as item 3 of §4.2. The group inverse of SUM
is instead the subtraction, given separately by `minus`. -/
def reflected (p : ℕ) : Equiv.Perm (ZMod p × ZMod p) where
  toFun x := (x.1, x.1 - x.2)
  invFun x := (x.1, x.1 - x.2)
  left_inv _ := Prod.ext rfl (sub_sub_cancel _ _)
  right_inv _ := Prod.ext rfl (sub_sub_cancel _ _)

def linear (a : Q) (x : LevelReduction.Wire one Σp) : ℂ :=
  QuditPauli.phaseChar p (a * letter (x ()))

def quadratic (a : Q) (x : LevelReduction.Wire two Σp) : ℂ :=
  QuditPauli.phaseChar p (a * (letter (x none) * letter (x (some ()))))

def matrix : {b : Bool} → FieldGate p b → Act Σp (width b) (width b)
  | _, .idle => 1
  | _, .shift a => forwardMatrix (onOne (Equiv.addRight a))
  | _, .scale a => forwardMatrix (onOne a.mulLeft)
  | _, .plus => forwardMatrix (adder p)
  | _, .minus => forwardMatrix (adder p).symm
  | _, .reflect => forwardMatrix (onTwo (reflected p))
  | _, .swap => forwardMatrix (onTwo (Equiv.prodComm _ _))
  | _, .phase a => Matrix.diagonal (linear a)
  | _, .coupled a => Matrix.diagonal (quadratic a)

def weighted (t : Q) : {b : Bool} → FieldGate p b → FieldGate p b
  | _, .phase a => .phase (a * t)
  | _, .coupled a => .coupled (a * t)
  | _, g => g

theorem plus_matrix : matrix (.plus : FieldGate p true) = sumOnWires p := by
  change forwardMatrix (adder p) = sumOnWires p
  ext x y
  rw [forward_entry]
  change _ = if (letter (x none), letter (x (some ())) - letter (x none)) =
    (letter (y none), letter (y (some ()))) then 1 else 0
  apply ite_congr
  · exact propext ((twoBasis Σp).injective.eq_iff.symm)
  · exact fun _ => rfl
  · exact fun _ => rfl

theorem phase_norm (x : Q) : star (QuditPauli.phaseChar p x) * QuditPauli.phaseChar p x = 1 := by
  rw [GenPauli.star_addChar, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

theorem gram (g : FieldGate p b) : g.matrixᴴ * g.matrix = 1 := by
  cases g
  · simp [matrix]
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact forward_gram _
  · exact phase_gram (fun _ => phase_norm _)
  exact phase_gram (fun _ => phase_norm _)

theorem tp (g : FieldGate p b) : (KrausFamily.single g.matrix).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, g.gram]

/-- Additional symbols are kept visible and require their own recipes. -/
def extend (G : Alphabet Σp) : Alphabet Σp where
  Symbol := (Sigma (FieldGate p)) ⊕ G.Symbol
  input := Sum.elim (fun g => width g.1) G.input
  output := Sum.elim (fun g => width g.1) G.output
  gate
    | .inl ⟨_, g⟩ => KrausFamily.single g.matrix
    | .inr g => G.gate g
  complete
    | .inl ⟨_, g⟩ => g.tp
    | .inr g => G.complete g

def port (G : Alphabet Σp) (g : FieldGate p b) : Primitive (extend G) g.matrix :=
  Primitive.symbol (G := extend G) (Sum.inl ⟨b, g⟩) g.matrix rfl

end FieldGate

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
