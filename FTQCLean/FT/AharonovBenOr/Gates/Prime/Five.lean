/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Inverse
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Extension

/-!
# An ordered triple among five physical field registers

The two active coordinates are extended by one borrowed coordinate.
The remaining two are acted on by the identity. The equivalence
is only a reordering of the five coordinates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

abbrev Rest := Unit ⊕ Fin 2
abbrev Slot := Fin 5 ≃ Fin 2 ⊕ Rest

def splitRest (X : Type) : (Rest → X) ≃ X × (Fin 2 → X) :=
  (Equiv.sumArrowEquivProdArrow Unit (Fin 2) X).trans
    ((Equiv.funUnique Unit X).prodCongr (Equiv.refl _))

def active (X : Type) (e : Slot) : (Fin 5 → X) ≃ ((X × X) × X) × (Fin 2 → X) :=
  (cut X e).trans (((finTwoArrowEquiv X).prodCongr (splitRest X)).trans
    (Equiv.prodAssoc _ _ _).symm)

theorem compose (e : Slot) (u : U₂) :
    located (active F e) (packed u) =
      located (cut F e) (relabel (finTwoArrowEquiv F) u) := by
  apply Subtype.ext
  ext x y
  change factor (active F e) (factor (Equiv.refl T) u.val) x y =
    factor (cut F e) (relabel (finTwoArrowEquiv F) u).val x y
  rw [factor_entry, factor_entry, factor_entry, relabel_apply, Matrix.submatrix_apply]
  let i := cut F e x
  let j := cut F e y
  let s := splitRest F
  let a := finTwoArrowEquiv F
  change (if (s i.2).2 = (s j.2).2 then
      if (s i.2).1 = (s j.2).1 then u.val (a i.1) (a j.1) else 0 else 0) =
    if i.2 = j.2 then u.val (a i.1) (a j.1) else 0
  have he : i.2 = j.2 ↔ (s i.2).1 = (s j.2).1 ∧ (s i.2).2 = (s j.2).2 :=
    s.injective.eq_iff.symm.trans Prod.ext_iff
  split_ifs <;> grind

def native (p : ℕ) [Fact p.Prime] : Set (Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ) :=
  Set.range fun x : Slot × Basic p => located (active (ZMod p) x.1) (primitive x.2)

theorem native_finite : (native p).Finite := Set.finite_range _

end

end FTQCLean.AharonovBenOr.PrimeGates
