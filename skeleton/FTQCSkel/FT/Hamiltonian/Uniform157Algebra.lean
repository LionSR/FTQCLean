/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent157

/-!
# Lemma 15.7: a decoder from decoded values and logical shifts

The ideal \*-decoder of Gottesman's Section 14.4.2 is determined by two families of operators on
the simulation: the decoded value of every configuration (the logical `Z` operators, which are
diagonal) and the logical shifts (the logical `X` operators with their corrections). This file
proves the algebraic half: a classical decoding map `d : X → Y` into a commutative group and a
representation `sh` of a subgroup `T` of `Y` by isometries that move the fibres of `d` define an
isometry `Dec : ℂ^X → ℂ^Y ⊗ ℂ^X` that is supported on the decoded values, intertwines the shifts
with the translations of `Y` and commutes with the functions of the decoded value:
`Dec ξ (y, ·) = sh y (ξ restricted to the fibre of y)`.

## Main statements

* `QHam.exists_shiftDecoder`: the decoder of a decoding map with shifts.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4.2 (the \*-decoder); Lemma 15.7 (p. 312), eq. (15.67).
-/

open Finset

namespace QHam

/-- The restriction of an amplitude vector to the fibre of `d` over `y`. -/
def fibreRestrict {X Y : Type} [DecidableEq Y] (d : X → Y) (y : Y) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun ξ := fun p => if d p = y then ξ p else 0
  map_add' ξ ξ' := by
    funext p
    by_cases h : d p = y <;> simp [h]
  map_smul' c ξ := by
    funext p
    by_cases h : d p = y <;> simp [h]

/-- **The decoder of a decoding map with shifts**: the component at the decoded value `y` is the
shift by `y` of the restriction to the fibre of `y`. -/
def shiftDecoder {X Y : Type} [DecidableEq Y] (d : X → Y)
    (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ)) : (X → ℂ) →ₗ[ℂ] (Y × X → ℂ) where
  toFun ξ := fun q => sh q.1 (fibreRestrict d q.1 ξ) q.2
  map_add' ξ ξ' := by
    funext q
    simp
  map_smul' c ξ := by
    funext q
    simp

/-- The decoder commutes with the functions of the decoded value. -/
theorem shiftDecoder_mul {X Y : Type} [DecidableEq Y] (d : X → Y)
    (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (φ : Y → ℂ) (ξ : X → ℂ) (y : Y) (j : X) :
    shiftDecoder d sh (fun p => φ (d p) * ξ p) (y, j) = φ y * shiftDecoder d sh ξ (y, j) := by
  have e : fibreRestrict d y (fun p => φ (d p) * ξ p) = φ y • fibreRestrict d y ξ := by
    funext p
    by_cases h : d p = y <;> simp [fibreRestrict, h]
  simp [shiftDecoder, e]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

-- SKEL unit=g15.lu_algebra size=S route=fibre of basis vector; map_zero of the shift
/-- The decoder is supported on the decoded values. -/
theorem shiftDecoder_single_ne_zero (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (p : X)
    (q : Y × X) (h : shiftDecoder d sh (Pi.single p 1) q ≠ 0) : q.1 = d p :=
  sorry

-- SKEL unit=g15.lu_algebra size=M route=sum over y of the fibres; each shift is an isometry
/-- The decoder preserves the inner product. -/
theorem shiftDecoder_inner (T : AddSubgroup Y) (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hd : ∀ p, d p ∈ T)
    (hiso : ∀ t ∈ T, ∀ ξ ξ' : X → ℂ,
      ∑ p, star (sh t ξ p) * sh t ξ' p = ∑ p, star (ξ p) * ξ' p)
    (ξ ξ' : X → ℂ) :
    ∑ q, star (shiftDecoder d sh ξ q) * shiftDecoder d sh ξ' q = ∑ p, star (ξ p) * ξ' p :=
  sorry

-- SKEL unit=g15.lu_algebra size=M route=restrict to fibre y after sh t = sh t after fibre y+t
/-- The decoder intertwines the shifts with the translations of the decoded value. -/
theorem shiftDecoder_shift (T : AddSubgroup Y) (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hd : ∀ p, d p ∈ T)
    (hadd : ∀ t ∈ T, ∀ t' ∈ T, sh (t + t') = sh t ∘ₗ sh t')
    (hsec : ∀ t ∈ T, ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → d p' + t = d p)
    (t : Y) (ht : t ∈ T) (ξ : X → ℂ) (y : Y) (j : X) :
    shiftDecoder d sh (sh t ξ) (y, j) = shiftDecoder d sh ξ (y + t, j) :=
  sorry

/-- **The decoder of a decoding map with shifts** (Section 14.4.2): a map `d` into a commutative
group, with values in a subgroup `T`, and a representation `sh` of `T` by isometries of the
amplitude vectors, `sh t` sending the vectors on the fibre of `y + t` to vectors on the fibre of
`y`, define an isometry `Dec` supported on the decoded values that intertwines the shifts with
the translations and commutes with the functions of the decoded value. -/
theorem exists_shiftDecoder (T : AddSubgroup Y) (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hd : ∀ p, d p ∈ T)
    (hadd : ∀ t ∈ T, ∀ t' ∈ T, sh (t + t') = sh t ∘ₗ sh t')
    (hiso : ∀ t ∈ T, ∀ ξ ξ' : X → ℂ,
      ∑ p, star (sh t ξ p) * sh t ξ' p = ∑ p, star (ξ p) * ξ' p)
    (hsec : ∀ t ∈ T, ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → d p' + t = d p) :
    ∃ Dec : (X → ℂ) →ₗ[ℂ] (Y × X → ℂ),
      (∀ ξ ξ' : X → ℂ, ∑ q, star (Dec ξ q) * Dec ξ' q = ∑ p, star (ξ p) * ξ' p) ∧
      (∀ p q, Dec (Pi.single p 1) q ≠ 0 → q.1 = d p) ∧
      (∀ t ∈ T, ∀ (ξ : X → ℂ) (y : Y) (j : X), Dec (sh t ξ) (y, j) = Dec ξ (y + t, j)) ∧
      ∀ (φ : Y → ℂ) (ξ : X → ℂ) (y : Y) (j : X),
        Dec (fun p => φ (d p) * ξ p) (y, j) = φ y * Dec ξ (y, j) :=
  ⟨shiftDecoder d sh, shiftDecoder_inner T d sh hd hiso, shiftDecoder_single_ne_zero d sh,
    shiftDecoder_shift T d sh hd hadd hsec, shiftDecoder_mul d sh⟩

end QHam
