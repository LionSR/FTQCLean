/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ProgramFault
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Rectangles

/-!
# A recovery whose single faults damage a fixed site

The recovery circuit of the polynomial library uses one syndrome of each kind, read with a source
that is accepted or rejected according to measured records. After one fault the damaged site then
depends on these records. In the sense of Definition 17 of Aharonov and Ben-Or the damaged site
has to be a function of the fault alone.

Here each syndrome is measured twice, and a lane corrects its letter only if both words that it
receives have the same syndrome. The sources are uniform superpositions over the code. Each of them
is the Fourier transform of a superposition over the dual code, whose support has been corrected in
the same way.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

local notation "κ" => ZMod p
local notation "G₁" => polynomialAlphabet p
local notation "∅ₚ" => vacuum p
local notation "Letters" => Layout.many I (cell p)

/-- Add a letter to each of two others. -/
def sumTwo (p : ℕ) : Equiv.Perm (ZMod p × ZMod p × ZMod p) where
  toFun z := (z.1, z.1 + z.2.1, z.1 + z.2.2)
  invFun z := (z.1, z.2.1 - z.1, z.2.2 - z.1)
  left_inv z := by simp
  right_inv z := by simp

open _root_.Classical in
/-- Two words with the same syndrome give the correction of the first; otherwise nothing is
done. -/
def doubleDecision (C : LinearCode κ I) : Decision I κ (κ × κ) := fun i r =>
  if (fun j => (r j).1) - (fun j => (r j).2) ∈ C then
    Equiv.addRight (-correctionLeader C (fun j => (r j).1) i) else Equiv.refl _

variable [Nonempty I]

/-- Correct the letters of a block to the code `C`, with two syndromes measured by means of the
pairs of words from `P`. -/
def doublePass (C : LinearCode κ I) (P : Program G₁ ∅ₚ ((duo p).many I)) :
    Program G₁ Letters Letters :=
  interact (cell p) (duo p) (doubleDecision C) P (sumTwo p)

/-- A superposition over the dual code `D`, corrected to `D` and rotated. -/
def guarded (D : LinearCode κ I) (w : I → κˣ) : Program G₁ ∅ₚ Letters :=
  ((seed D).seq (doublePass D (pairSource (seed D) (seed D) rfl))).seq (spin w)

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (f : PolynomialFrame I p)

local notation "G₁" => polynomialAlphabet p
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-- The uniform superposition over the words of low degree. -/
def lowSource : LevelReduction.Program G₁ (vacuum p) Letters :=
  guarded (zeroLabelCode f.points f.nz (2 * f.degree)) fun i => -f.weights i

/-- The uniform superposition over the words of high degree. -/
def highSource : LevelReduction.Program G₁ (vacuum p) Letters :=
  guarded (zeroLabelCode f.points f.nz f.degree) f.weights

/-- Correction of a block with two syndromes of each kind. -/
def refresh : LevelReduction.Program G₁ Letters Letters :=
  (((doublePass Low (pairSource f.lowSource f.lowSource rfl)).seq (spin f.weights)).seq
    (doublePass High (pairSource f.highSource f.highSource rfl))).seq (spin fun i => -f.weights i)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
