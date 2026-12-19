/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157

/-!
# Lemma 15.7: a record-respecting decoder from two periodic Gram forms

The linear algebra behind the decoder of Gottesman's Lemma 15.7, eq. (15.63), with no circuit.
Let `f` and `g` assign records to two finite sets `X` and `Y`, let `T` be a group of record
shifts, `R` a space of amplitude vectors on `X` whose Gram forms by record are invariant under
`T`, and `F` a space of amplitude vectors on `Y` closed under restriction to the classes of `T`
and with the same invariance. If every record that `R` reaches is reached by `F`, there is an
isometry from the amplitude vectors on `X` to the amplitude vectors on `Y` with junk `X` that
respects the records and sends `R` into `F` tensored with the junk space.

The isometry is the sum over the records `r` of `φ_r ⊗ L_r`, with `L_r` an isometry of the
sector `r` of `X` into the junk space, equal on `R` along a class of `T`, and `φ_r` the sector
`r` of a vector of `F` supported on the class of `r`, with sectors of norm one.

## Main statements

* `QHam.exists_sector_isometries`: the isometries `L_r`.
* `QHam.exists_sector_reference`: the reference vectors of `F`.
* `QHam.exists_recDecoder_of_gram`: the decoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63).
-/

open Finset

namespace QHam

open QCoh CoherentTower

variable {X Y Rc : Type} [Fintype X] [Fintype Y] [AddCommGroup Rc] [DecidableEq Rc]

-- SKEL unit=g15.lc_sector size=M route=inclusion at a class representative, LinearIsometry.extend
/-- **The sector isometries.** If the Gram forms by record of a space `R` are invariant under
the shifts of `T`, there are linear maps `L r`, isometric on the sector `r` and zero on the other
sectors, that agree on `R` along every class of `T`. -/
theorem exists_sector_isometries (f : X → Rc) (T : AddSubgroup Rc) (R : Submodule ℂ (X → ℂ))
    (hR : ∀ ξ ∈ R, ∀ ξ' ∈ R, ∀ t ∈ T, ∀ r, gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r) :
    ∃ L : Rc → (X → ℂ) →ₗ[ℂ] (X → ℂ),
      (∀ r ξ ξ', ∑ j, star (L r ξ j) * L r ξ' j = gramQ f ξ ξ' r) ∧
        ∀ ξ ∈ R, ∀ t ∈ T, ∀ r, L (r + t) ξ = L r ξ := by
  sorry

-- SKEL unit=g15.lc_sector size=M route=restrict a witness to its class, normalise a sector
/-- **The reference vectors.** If `F` is closed under restriction to the classes of `T`, has
sector norms invariant under `T`, and reaches every record of `S`, there are vectors `φ r` of
`F`, depending only on the class of `r`, supported on the class of `r`, whose sector `r` has
norm one for `r` in `S`. -/
theorem exists_sector_reference (g : Y → Rc) (T : AddSubgroup Rc) (F : Submodule ℂ (Y → ℂ))
    (hF : ∀ η ∈ F, ∀ t ∈ T, ∀ r, gramQ g η η (r + t) = gramQ g η η r)
    (hres : ∀ η ∈ F, ∀ r₀, Set.indicator {q | g q - r₀ ∈ T} η ∈ F) (S : Set Rc)
    (hS : ∀ r ∈ S, ∃ η ∈ F, ∃ q, g q = r ∧ η q ≠ 0) :
    ∃ φ : Rc → Y → ℂ, (∀ r, φ r ∈ F) ∧ (∀ r, ∀ t ∈ T, φ (r + t) = φ r) ∧
      (∀ r q, φ r q ≠ 0 → g q - r ∈ T) ∧ ∀ r ∈ S, gramQ g (φ r) (φ r) r = 1 := by
  sorry

-- SKEL unit=g15.lc_sector size=M route=D ξ (q, j) = ψ (g q) q * L (g q) ξ j
/-- **A record-respecting decoder from two periodic Gram forms.** Under the hypotheses of the
module docstring there is an isometry from the amplitude vectors on `X` to those on `Y × X`
that respects the records and sends `R` into the vectors whose slices lie in `F`. -/
theorem exists_recDecoder_of_gram [DecidableEq X] (f : X → Rc) (g : Y → Rc) (T : AddSubgroup Rc)
    (R : Submodule ℂ (X → ℂ)) (F : Submodule ℂ (Y → ℂ))
    (hR : ∀ ξ ∈ R, ∀ ξ' ∈ R, ∀ t ∈ T, ∀ r, gramQ f ξ ξ' (r + t) = gramQ f ξ ξ' r)
    (hF : ∀ η ∈ F, ∀ t ∈ T, ∀ r, gramQ g η η (r + t) = gramQ g η η r)
    (hres : ∀ η ∈ F, ∀ r₀, Set.indicator {q | g q - r₀ ∈ T} η ∈ F)
    (hsupp : ∀ ξ ∈ R, ∀ p, ξ p ≠ 0 → ∃ η ∈ F, ∃ q, g q = f p ∧ η q ≠ 0)
    (hrange : ∀ p, ∃ q, g q = f p) :
    ∃ D : (X → ℂ) →ₗ[ℂ] (Y × X → ℂ), IsRecDecoder f g D ∧ ∀ ξ ∈ R, D ξ ∈ slices X F := by
  sorry

end QHam
