/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Fourier

/-!
# The finite projective gate set on a data register and a digit

The generating set is explicitly closed under inversion. As in
Definition 19, scalar matrices are adjoined only for the density
statement.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

def ScalarSet (N : Type) [Fintype N] [DecidableEq N] : Set (Matrix.unitaryGroup N ℂ) :=
  {g | ∃ z : ℂ, (g : Matrix N N ℂ) = z • 1}

structure Universal (S : Set Un) : Prop where
  inverse : ∀ g ∈ S, g⁻¹ ∈ S
  projective : Dense (Subgroup.closure (S ∪ ScalarSet N) : Set Un)

local notation "XQ" => N × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (N × ZMod 17) ℂ
local notation "MQ" => Matrix (N × ZMod 17) (N × ZMod 17) ℂ

abbrev Core (N : Type) := Equiv.Perm (N × ZMod 17) ⊕ ((N × ZMod 17) ⊕ Unit)

def basic (N : Type) [Fintype N] [DecidableEq N] : Core N →
    Matrix.unitaryGroup (N × ZMod 17) ℂ
  | .inl e => permutation e
  | .inr (.inl a) => axis a omega17 omega_norm
  | .inr (.inr _) => spread N

def gates (N : Type) [Fintype N] [DecidableEq N] :
    Set (Matrix.unitaryGroup (N × ZMod 17) ℂ) :=
  Set.range (basic N) ∪ Set.range (fun x => (basic N x)⁻¹)

theorem gates_finite : (gates N).Finite := by
  classical
  exact (Set.finite_range _).union (Set.finite_range _)

theorem gates_universal [Nontrivial N] : Universal (gates N) := by
  constructor
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact .inr ⟨x, rfl⟩
    exact .inl ⟨x, (inv_inv _).symm⟩
  let H := Subgroup.closure (gates N ∪ ScalarSet XQ)
  have hg : AllPhases H := fun _ h => Subgroup.subset_closure (.inr h)
  have hh (x : Core N) : basic N x ∈ H := Subgroup.subset_closure (.inl (.inl ⟨_, rfl⟩))
  have hp : AllPerm H := fun e => hh (.inl e)
  have hr : Root H := ⟨omega17, omega_norm, omega_nonreal, fun x => hh (.inr (.inl x))⟩
  have hf : spread N ∈ H := hh (.inr (.inr ()))
  obtain ⟨a, b, h⟩ := exists_pair_ne N
  exact dense hg hp hr hf spread_mixes (fun he => h (Prod.mk.inj he).1) (spread_overlap h)

end

end FTQCLean.AharonovBenOr.PolynomialDensity
