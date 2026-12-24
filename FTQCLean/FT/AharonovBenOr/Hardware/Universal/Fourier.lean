/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome
import FTQCLean.FT.GateDensity.ProjectiveUniversality

/-!
# A universal set with one Fourier gate

Permutations, a phase on single basis states and one weighted Fourier gate on a digit in the field
of 17 elements are projectively universal on a data register and the digit.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

namespace FTQCLean.GateDensity

open AharonovBenOr

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

/-!
## The actual seventeen-dimensional gate

Use the zero column of one weighted Fourier gate, leaving the
data word alone. The two exchanged basis states differ on data
and both have last digit zero. Only a single Fourier is needed.
-/

section

local instance mu14Inst1 : Fact (Nat.Prime 17) := ⟨by decide⟩

local notation "Q" => ZMod 17
local notation "XQ" => N × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (N × ZMod 17) ℂ
local notation "MQ" => Matrix (N × ZMod 17) (N × ZMod 17) ℂ

def omega17 := QuditPauli.phaseChar 17 1

theorem omega_norm : ‖omega17‖ = 1 := by
  rw [omega17, QuditPauli.phaseChar, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem omega_nonreal : omega17.im ≠ 0 := by
  intro h
  have he : star omega17 = omega17 := by
    apply Complex.ext <;> simp [h]
  rw [omega17, GenPauli.star_addChar] at he
  exact (by decide : (-1 : ZMod 17) ≠ 1) (QuditPauli.phaseChar_injective 17 he)

def spread (N : Type) [Fintype N] [DecidableEq N] : Matrix.unitaryGroup (N × ZMod 17) ℂ :=
  ⟨(1 : Matrix N N ℂ) ⊗ₖ weightedFourier 17 1, Matrix.kronecker_mem_unitary
    (one_mem (Matrix.unitaryGroup N ℂ)) (weightedFourier_unitary _ _)⟩

def scale : ℂ := ((Real.sqrt 17 : ℝ) : ℂ)⁻¹

theorem scale_square : scale * scale = 1 / 17 := by
  have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  rw [scale, ← mul_inv, ← Complex.ofReal_mul, h, one_div]
  norm_num

theorem spread_entry (a b : N) (x : Q) :
    (spread N : MQ) (a, 0) (b, x) = if a = b then scale else 0 := by
  change ((1 : Mat) ⊗ₖ weightedFourier 17 1) _ _ = _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, weightedFourier_apply, scale,
    AddChar.map_zero_eq_one]

theorem spread_mixes [Nonempty N] : Mixes (spread N) := by
  let a : N := Classical.choice ‹Nonempty N›
  have hs : scale ≠ 0 := fun h => by
    have hv := scale_square
    norm_num [h] at hv
  refine ⟨(a, 0), (a, 0), (a, 1), by simp, ?_, ?_⟩ <;> simp [spread_entry, hs]

theorem spread_overlap (h : a ≠ b) :
    ((17 : ℕ) : ℂ) * (gap (a, (0 : Q)) (b, 0)
        ((spread N : Matrix (N × Q) (N × Q) ℂ) *ᵥ direction (a, 0) (b, 0)) *
      gap (a, (0 : Q)) (b, 0)
        ((spread N : Matrix (N × Q) (N × Q) ℂ)ᴴ *ᵥ direction (a, 0) (b, 0)) - 2) =
      ((-30 : ℤ) : ℂ) := by
  have hc : star scale = scale := by simp [scale]
  simp only [gap_mul, Matrix.conjTranspose_apply, spread_entry,
    h, h.symm, ite_true, ite_false, hc, star_zero]
  push_cast
  linear_combination 68 * scale_square

end

/-!
## The finite projective gate set on a data register and a digit

The generating set is explicitly closed under inversion. As in
Definition 19, scalar matrices are adjoined only for the density
statement.
-/

section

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
  have hk : ((-30 : ℤ) : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact dense hg hp hr hf spread_mixes (fun he => h (Prod.mk.inj he).1) (spread_overlap h)
    hk

end

theorem finite_phase_gap [Nontrivial N] :
    ∃ S : Set (Matrix.unitaryGroup (N × ZMod 17) ℂ), S.Finite ∧ Universal S ∧
      ∃ (V : Matrix.unitaryGroup (N × ZMod 17) ℂ) (ε : ℝ), 0 < ε ∧
        ∀ l : List (Matrix.unitaryGroup (N × ZMod 17) ℂ), (∀ g ∈ l, g ∈ S) →
          ε ≤ ‖(l.prod : Matrix (N × ZMod 17) (N × ZMod 17) ℂ) - V‖ :=
  ⟨_, representatives_finite gates_finite, gates_universal.representatives,
    phase_gap (gates N)⟩

end

end FTQCLean.GateDensity
