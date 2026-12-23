/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PrimeControl
import FTQCLean.FT.AharonovBenOr.Density.Universal.Relabel
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Universal

/-!
# The controlled shift in a finite universal two-site presentation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame
open ReversibleArithmetic PolynomialDensity Target

namespace PrimeInput

variable {p : ℕ} [Fact p.Prime]

def plane (p : ℕ) [Fact p.Prime] : SetUp (fieldPorts p) where
  blank := (0 : ZMod p)
  arity := two
  letters := relabel (twoBasis (fieldPorts p)) '' PrimeGates.plane p

theorem valid (hp : 3 < p) : (plane p).Valid :=
  ⟨inferInstanceAs (Nontrivial (ZMod p)), inferInstanceAs (Nontrivial (Option Unit)),
    (PrimeGates.plane_universal hp).relabeling (twoBasis (fieldPorts p))⟩

theorem finite (p : ℕ) [Fact p.Prime] : (plane p).letters.Finite :=
  PrimeGates.plane_finite.image _

def sumPerm (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) :=
  controlledAdd (id : ZMod p → ZMod p)

def addition (p : ℕ) [Fact p.Prime] : (plane p).letters :=
  ⟨relabel (twoBasis (fieldPorts p)) (permutation (sumPerm p)),
    ⟨_, .inl (.inl ⟨_, rfl⟩), rfl⟩⟩

theorem permutation_matrix {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (e : X ≃ Y) (u : Equiv.Perm Y) :
    (relabel e (permutation u)).val = forwardMatrix (e.trans (u.trans e.symm)) := by
  rw [relabel_apply]
  ext x y
  change forwardMatrix u (e x) (e y) = _
  rw [forward_entry, forward_entry]
  apply if_congr _ rfl rfl
  exact e.symm_apply_eq.symm

theorem addition_eq (p : ℕ) [Fact p.Prime] :
    (addition p).val.val = controlled (shift p) := by
  rw [← sum_matrix]
  exact permutation_matrix (twoBasis (fieldPorts p)) (sumPerm p)

def gate (p : ℕ) [Fact p.Prime] : Control (alphabet (plane p)).clocked :=
  Control.letter (W := plane p) (addition p) (Equiv.refl two) (shift p) (addition_eq p)

end PrimeInput

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
