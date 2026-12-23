/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Product
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Field

/-!
# The timed physical Toffoli operation

Both degree changes are connected programs with explicit waits on
the two control words. The sole operation between them is one
transversal layer of primitive generalized Toffoli gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

local notation "Triple" => Layout.many I (threeCells p)

omit [Nonempty I] in
theorem triple_encoded :
    (threeCells p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) = f.tripleCode := by
  ext x a
  let X := ((threeCells p).byColumn I).symm x
  let A := (threeCells p).unpack.symm a
  change (∏ j : Option Unit ⊕ Unit, f.encodeWord (X j) (A j)) = _
  rw [Fintype.prod_sum_type, Fintype.prod_option, Fintype.prod_unique, Fintype.prod_unique]
  rfl

theorem triple_gate :
    Layout.readGate (threeCells p) (threeCells p) (forwardMatrix (productShift p)) =
      forwardMatrix (tripleAdd p) :=
  LevelReduction.Program.exposed_perm (threeCells p).unpack _

def multiplyLayer (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] [DecidableEq I]
    [Nonempty I] :=
  LevelReduction.Program.Batch.assemble (t := 1) (fun _ : I => multiply p) (fun _ => rfl)

def physicalToffoli : LevelReduction.Program G₁ Triple Triple :=
  ((spectators (twoCells p) f.physicalRaise).seq (multiplyLayer p I).program).seq
    (spectators (twoCells p) f.physicalLower)

theorem multiply_moves :
    Moves (multiplyLayer p I).program 1 f.raised (f.raised * forwardMatrix (tripleAdd p)) := by
  rw [← f.raised_product]
  exact batch_moves _ (fun _ => forward_gram _) (fun _ => multiply_matrix.line) _

theorem toffoli_moves (hk : 0 < f.budget) :
    Moves f.physicalToffoli 1 f.tripleCode (f.tripleCode * forwardMatrix (tripleAdd p)) := by
  have h₁ : Moves (spectators (twoCells p) f.physicalRaise) 1 f.tripleCode f.raised :=
    Moves.spectators (twoCells p) f.controls (f.physical_raise_moves hk)
  have h₂ : Moves (spectators (twoCells p) f.physicalLower) 1 f.raised f.tripleCode :=
    Moves.spectators (twoCells p) f.controls (f.physical_lower_moves hk)
  intro n A hn ha
  exact Moves.seq (Moves.seq h₁ f.multiply_moves) (Moves.pre h₂ _) hn ha

def productPart (hb : f.budget = 1) {w : ℕ} (hw : f.physicalToffoli.time ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr Extra.toffoli)) (f.guardTime w) := by
  have hv : forwardMatrix (productShift p) ∈ alphabetSpace G₁ (Sum.inr Extra.toffoli) :=
    Submodule.subset_span
      (s := Set.range (KrausFamily.single (forwardMatrix (productShift p))).op) ⟨(), rfl⟩
  refine protectedPart (L := threeCells p) (M := threeCells p) (f.tripleBank hp hk)
    (f.single_site hp hk hb) _ hv _ hw ?_
  change Moves _ _ ((threeCells p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord))
    ((threeCells p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) *
      Layout.readGate (threeCells p) (threeCells p) (forwardMatrix (productShift p)))
  rw [triple_encoded, triple_gate]
  exact f.toffoli_moves hk

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
