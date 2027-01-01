/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157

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

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- The restriction of a basis vector to a fibre is the basis vector or zero. -/
theorem fibreRestrict_single (d : X → Y) (y : Y) (p : X) (c : ℂ) :
    fibreRestrict d y (Pi.single p c) = if d p = y then Pi.single p c else 0 := by
  funext p'
  by_cases hp : p' = p
  · subst hp
    by_cases h : d p' = y <;> simp [fibreRestrict, h]
  · by_cases h : d p = y <;> simp [fibreRestrict, h, hp]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
/-- The restriction to a fibre outside the subgroup containing every decoded value vanishes. -/
theorem fibreRestrict_eq_zero_of_notMem (T : AddSubgroup Y) (d : X → Y) (hd : ∀ p, d p ∈ T)
    {y : Y} (hy : y ∉ T) (ξ : X → ℂ) : fibreRestrict d y ξ = 0 := by
  funext p
  have h : d p ≠ y := fun h => hy (h ▸ hd p)
  simp [fibreRestrict, h]

omit [Fintype X] [Fintype Y] [AddCommGroup Y] in
/-- The decoder is supported on the decoded values. -/
theorem shiftDecoder_single_ne_zero (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (p : X)
    (q : Y × X) (h : shiftDecoder d sh (Pi.single p 1) q ≠ 0) : q.1 = d p := by
  by_contra hq
  apply h
  have h0 : fibreRestrict d q.1 (Pi.single p 1) = 0 := by
    simp [fibreRestrict_single, Ne.symm hq]
  simp [shiftDecoder, h0]

omit [DecidableEq X] in
/-- The decoder preserves the inner product. -/
theorem shiftDecoder_inner (T : AddSubgroup Y) (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hd : ∀ p, d p ∈ T)
    (hiso : ∀ t ∈ T, ∀ ξ ξ' : X → ℂ,
      ∑ p, star (sh t ξ p) * sh t ξ' p = ∑ p, star (ξ p) * ξ' p)
    (ξ ξ' : X → ℂ) :
    ∑ q, star (shiftDecoder d sh ξ q) * shiftDecoder d sh ξ' q = ∑ p, star (ξ p) * ξ' p := by
  have key : ∀ y : Y,
      ∑ j, star (sh y (fibreRestrict d y ξ) j) * sh y (fibreRestrict d y ξ') j =
        ∑ p, if d p = y then star (ξ p) * ξ' p else 0 := by
    intro y
    have e : ∑ p, star (fibreRestrict d y ξ p) * fibreRestrict d y ξ' p =
        ∑ p, if d p = y then star (ξ p) * ξ' p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : d p = y <;> simp [fibreRestrict, h]
    rw [← e]
    by_cases hy : y ∈ T
    · exact hiso y hy _ _
    · simp [fibreRestrict_eq_zero_of_notMem T d hd hy]
  calc ∑ q, star (shiftDecoder d sh ξ q) * shiftDecoder d sh ξ' q
      = ∑ y, ∑ j, star (sh y (fibreRestrict d y ξ) j) * sh y (fibreRestrict d y ξ') j :=
        Fintype.sum_prod_type _
    _ = ∑ y, ∑ p, if d p = y then star (ξ p) * ξ' p else 0 :=
        Finset.sum_congr rfl fun y _ => key y
    _ = ∑ p, star (ξ p) * ξ' p := by
        rw [Finset.sum_comm]
        simp

omit [Fintype X] [Fintype Y] in
/-- A shift by `t` followed by the restriction to the fibre of `y` is the restriction to the fibre
of `y + t` followed by the shift. -/
theorem fibreRestrict_comp_shift [Finite X] (d : X → Y) (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (t : Y)
    (hsec : ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → d p' + t = d p) (y : Y) :
    fibreRestrict d y ∘ₗ sh t = sh t ∘ₗ fibreRestrict d (y + t) := by
  refine LinearMap.pi_ext fun p c => ?_
  have hc : (Pi.single p c : X → ℂ) = c • Pi.single p 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hc]
  funext p'
  simp only [LinearMap.comp_apply, map_smul, fibreRestrict_single]
  by_cases h0 : sh t (Pi.single p 1) p' = 0
  · by_cases h : d p = y + t <;> simp [fibreRestrict, h, h0]
  · have e := hsec p p' h0
    have hiff : d p' = y ↔ d p = y + t := by
      rw [← e]
      exact (add_left_inj t).symm
    by_cases h : d p = y + t <;> simp [fibreRestrict, h, hiff]

omit [Fintype X] [Fintype Y] in
/-- The decoder intertwines the shifts with the translations of the decoded value. -/
theorem shiftDecoder_shift [Finite X] (T : AddSubgroup Y) (d : X → Y)
    (sh : Y → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (hd : ∀ p, d p ∈ T)
    (hadd : ∀ t ∈ T, ∀ t' ∈ T, sh (t + t') = sh t ∘ₗ sh t')
    (hsec : ∀ t ∈ T, ∀ p p', sh t (Pi.single p 1) p' ≠ 0 → d p' + t = d p)
    (t : Y) (ht : t ∈ T) (ξ : X → ℂ) (y : Y) (j : X) :
    shiftDecoder d sh (sh t ξ) (y, j) = shiftDecoder d sh ξ (y + t, j) := by
  have hl : fibreRestrict d y (sh t ξ) = sh t (fibreRestrict d (y + t) ξ) :=
    LinearMap.congr_fun (fibreRestrict_comp_shift d sh t (hsec t ht) y) ξ
  change sh y (fibreRestrict d y (sh t ξ)) j = sh (y + t) (fibreRestrict d (y + t) ξ) j
  rw [hl]
  by_cases hy : y ∈ T
  · rw [hadd y hy t ht]
    rfl
  · have hyt : y + t ∉ T := fun h => hy (by simpa using T.sub_mem h ht)
    simp [fibreRestrict_eq_zero_of_notMem T d hd hyt]

omit [DecidableEq Y] in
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
        Dec (fun p => φ (d p) * ξ p) (y, j) = φ y * Dec ξ (y, j) := by
  classical
  exact ⟨shiftDecoder d sh, shiftDecoder_inner T d sh hd hiso, shiftDecoder_single_ne_zero d sh,
    shiftDecoder_shift T d sh hd hadd hsec, shiftDecoder_mul d sh⟩

end QHam
