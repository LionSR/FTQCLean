/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Distance
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Equivalent codes

Two codes on `n` sites with the same local basis type are equivalent when one is obtained from
the other by applying a unitary to each site and then permuting the sites. Equivalent codes
have the same dimension and the same distance.

Source: Gottesman, Definition 2.8 and Proposition 2.13 (p. 42).

## Main definitions

* `QCode.localUnitary U Q`: the image of the code `Q` under the product `⨂ i, U i` of
  single-site matrices.
* `QCode.permuteSites σ Q`: the image of the code `Q` under the permutation `σ` of the sites.
* `QCode.IsEquivalent Q Q'`: `Q'` is obtained from `Q` by single-site unitaries followed by a
  permutation of the sites.

## Main statements

* `QCode.IsEquivalent.finrank_eq`, `QCode.IsEquivalent.distGE_iff`,
  `QCode.IsEquivalent.distance_eq`: Proposition 2.13.
-/

open Matrix

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- The image of the code `Q` under the product operator `⨂ i, U i`. -/
def localUnitary (U : ι → Matrix α α ℂ) (Q : QCode (ι → α)) : QCode (ι → α) :=
  Q.map (piKron U).mulVecLin

/-- The image of the code `Q` under the permutation `σ` of the sites: the state `ψ` is sent to
the state whose amplitude at a configuration `x` is the amplitude of `ψ` at `x ∘ σ`, so that
the tensor factor at site `i` moves to site `σ i`. -/
def permuteSites (σ : Equiv.Perm ι) (Q : QCode (ι → α)) : QCode (ι → α) :=
  Q.map (LinearMap.funLeft ℂ ℂ fun x : ι → α ↦ x ∘ σ)

/-- Two codes on the same sites with the same local basis type are equivalent when the second
is obtained from the first by a unitary on each site followed by a permutation of the sites
(Gottesman, Definition 2.8, p. 42, for any local dimension). -/
def IsEquivalent (Q Q' : QCode (ι → α)) : Prop :=
  ∃ (σ : Equiv.Perm ι) (U : ι → Matrix α α ℂ),
    (∀ i, U i ∈ Matrix.unitaryGroup α ℂ) ∧ Q' = permuteSites σ (localUnitary U Q)

-- SKEL unit=quantum.equivalence size=S route=both maps are injective: `piKron U` has the
--   inverse `piKron fun i ↦ (U i)ᴴ` (`piKron_mul`, `piKron_one`) and `funLeft` along a
--   bijection is a linear equivalence; `LinearEquiv.finrank_map_eq`
/-- Equivalent codes have the same dimension (Gottesman, Proposition 2.13, p. 42). -/
theorem IsEquivalent.finrank_eq {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') :
    Module.finrank ℂ Q' = Module.finrank ℂ Q := by
  sorry

-- SKEL unit=quantum.equivalence size=M route=conjugation by `piKron U` preserves
--   `IsSupportedOn S` (entrywise, the factors off `S` cancel by unitarity) and conjugation by
--   the site permutation maps support `S` to `S.map σ`; detectability transports along a
--   unitary by `mem_detectable_iff` rewritten through `star_mulVec_dotProduct_mulVec`
/-- Equivalent codes have the same distance bounds (Gottesman, Proposition 2.13, p. 42). -/
theorem IsEquivalent.distGE_iff {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') (d : ℕ) :
    DistGE Q' d ↔ DistGE Q d := by
  sorry

/-- Equivalent codes have the same distance (Gottesman, Proposition 2.13, p. 42). -/
theorem IsEquivalent.distance_eq {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') :
    distance Q' = distance Q := by
  refine le_antisymm ?_ ?_ <;> refine ENat.forall_natCast_le_iff_le.mp fun d hd ↦ ?_
  · exact le_distance_iff.mpr ((h.distGE_iff d).mp (le_distance_iff.mp hd))
  · exact le_distance_iff.mpr ((h.distGE_iff d).mpr (le_distance_iff.mp hd))

end QCode
