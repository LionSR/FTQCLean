/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Hardware
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.FourierBody
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialTransverse
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging

/-!
# The Fourier operation at a timed one-word boundary

This includes charged memory during auxiliary generation and during
private arithmetic, joint input damage, and arbitrary local replacements.
The same script can be installed behind two recovery passes.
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

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {m : ℕ}

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

omit [Nonempty I] in
theorem cell_encoded :
    (cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) = f.encodeWord := by
  exact congrArg (fun R : Matrix (LevelReduction.Wire one Ωb) (LevelReduction.Wire one Σp) ℂ =>
    R.submatrix ((cell p).byColumn I).symm (cell p).unpack.symm)
    (one_bank (show Mat Ωb Σp from f.encodeWord))

theorem cell_carries {P : LevelReduction.Program G₁ Letters Letters}
    {V : Act Σp one one} {U : Space Σp one one} (hv : V ∈ U)
    (h : Moves P 1 f.encodeWord (f.encodeWord * Layout.readGate (cell p) (cell p) V))
    {u : Stage G₁ m Γi one one} (he : u.forget = P.net) :
    Carries (f.polynomialCoding hp hk) u U := by
  refine Moves.carries (L := cell p) (M := cell p) (f.polynomial_site_code hp hk)
    hk hv (P := P) ?_ he
  change Moves P 1 ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord))
    ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) * _)
  rw [cell_encoded]
  exact h

theorem fourier_carries (c : κˣ) {u : Stage G₁ m Γi one one}
    (he : u.forget = (f.physicalFourier c).net) :
    Carries (f.polynomialCoding hp hk) u (alphabetSpace G₁ (Sum.inr (Extra.fourier c))) := by
  have hv : rotation c ∈ alphabetSpace G₁ (Sum.inr (Extra.fourier c)) :=
    Submodule.subset_span (s := Set.range (KrausFamily.single (rotation c)).op) ⟨(), rfl⟩
  refine f.cell_carries hp hk hv ?_ he
  exact f.physical_fourier_moves hk c

def fourierStage (c : κˣ) : Stage G₁ (f.physicalFourier c).size Γi one one :=
  Script.place (f.physicalFourier c).net le_rfl

theorem fourier_stage (c : κˣ) :
    let u := f.fourierStage c
    u.events.Nodup ∧ u.Timed ∧ u.ticks = (f.physicalFourier c).time ∧
      u.space = (f.physicalFourier c).space ∧
      ∀ h, tally h ≤ 1 → Stage.spread (f.polynomialCoding hp hk) u h
        (alphabetSpace G₁ (Sum.inr (Extra.fourier c))) := by
  let P := f.physicalFourier c
  have hd := Script.place_once P.net le_rfl
  exact ⟨hd, (Script.place_timed P.net le_rfl).mpr P.timed, Script.place_ticks _ _,
    Script.place_space _ _,
    (f.fourier_carries hp hk c (Script.place_forget P.net le_rfl)).spread hd⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
