/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Qubit
import FTQCLean.Pauli.Weight
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Finset.NoncommProd

/-!
# Products of `X`-type and of `Z`-type operators

`a ↦ X^a` and `b ↦ Z^b` are homomorphisms from the additive group of vectors to the Pauli group.
Hence a product of `X`-type operators is `X^a` for the sum `a` of the vectors
(`GenPauli.noncommProd_eq_ofX`), and the vectors `a` with `X^a` in a subgroup of the qubit Pauli
group form a subspace (`Pauli.xVectors`); similarly for `Z`.
-/

namespace GenPauli

variable {ι κ K A : Type*} [CommRing K] [AddCommGroup A] {φ : K →+ A} [Fintype ι]

/-- The homomorphism `a ↦ X^a`. -/
def ofXHom : Multiplicative (ι → K) →* GenPauli ι φ where
  toFun a := ofX a.toAdd
  map_one' := ofX_zero
  map_mul' a b := ofX_add a.toAdd b.toAdd

/-- The homomorphism `b ↦ Z^b`. -/
def ofZHom : Multiplicative (ι → K) →* GenPauli ι φ where
  toFun b := ofZ b.toAdd
  map_one' := ofZ_zero
  map_mul' a b := ofZ_add a.toAdd b.toAdd

private theorem noncommProd_eq_hom {V M : Type*} [AddCommMonoid V] [Monoid M]
    (e : Multiplicative V →* M) {s : Finset κ} {f : κ → M} (v : κ → V)
    (h : ∀ k ∈ s, f k = e (.ofAdd (v k)))
    (hcomm : (s : Set κ).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f hcomm = e (.ofAdd (∑ k ∈ s, v k)) := by
  rw [ofAdd_sum, ← Finset.noncommProd_eq_prod]
  exact (Finset.noncommProd_congr rfl h _).trans (Finset.map_noncommProd s _ _ e).symm

/-- A product of the operators `X^{v k}` is `X` to the sum of the vectors `v k`. -/
theorem noncommProd_eq_ofX {s : Finset κ} {f : κ → GenPauli ι φ} (v : κ → ι → K)
    (h : ∀ k ∈ s, f k = ofX (v k)) (hcomm : (s : Set κ).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f hcomm = ofX (∑ k ∈ s, v k) :=
  noncommProd_eq_hom ofXHom v h hcomm

/-- A product of the operators `Z^{v k}` is `Z` to the sum of the vectors `v k`. -/
theorem noncommProd_eq_ofZ {s : Finset κ} {f : κ → GenPauli ι φ} (v : κ → ι → K)
    (h : ∀ k ∈ s, f k = ofZ (v k)) (hcomm : (s : Set κ).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f hcomm = ofZ (∑ k ∈ s, v k) :=
  noncommProd_eq_hom ofZHom v h hcomm

theorem weight_ofX [DecidableEq K] (a : ι → K) :
    (ofX a : GenPauli ι φ).weight = hammingNorm a := by
  rw [weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

theorem weight_ofZ [DecidableEq K] (b : ι → K) :
    (ofZ b : GenPauli ι φ).weight = hammingNorm b := by
  rw [weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

end GenPauli

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- The vectors `x` with `X^x` in a subgroup `H` of the Pauli group. -/
def xVectors (H : Subgroup (Pauli ι)) : Submodule F2 (ι → F2) :=
  AddSubgroup.toZModSubmodule 2 (H.comap GenPauli.ofXHom).toAddSubgroup'

/-- The vectors `z` with `Z^z` in a subgroup `H` of the Pauli group. -/
def zVectors (H : Subgroup (Pauli ι)) : Submodule F2 (ι → F2) :=
  AddSubgroup.toZModSubmodule 2 (H.comap GenPauli.ofZHom).toAddSubgroup'

theorem mem_xVectors {H : Subgroup (Pauli ι)} {x : ι → F2} : x ∈ xVectors H ↔ ofX x ∈ H := Iff.rfl

theorem mem_zVectors {H : Subgroup (Pauli ι)} {z : ι → F2} : z ∈ zVectors H ↔ ofZ z ∈ H := Iff.rfl

end Pauli
