/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Additive.FreimanHom

/-!
# Affine maps are Freiman homomorphisms

`Mathlib.Combinatorics.Additive.FreimanHom` lists as TODO that affine maps are Freiman
homomorphisms. We prove this: post-multiplying an `n`-Freiman homomorphism by a constant gives an
`n`-Freiman homomorphism, and in a cancellative codomain the same holds for Freiman isomorphisms.
Hence `x ↦ φ x * c` for a monoid hom `φ` is a Freiman homomorphism of every order, and a Freiman
isomorphism onto its image when `φ` is injective. In particular `x ↦ a * x + b` on `ℤ`, `a ≠ 0`,
is a Freiman isomorphism of every order.

## Main results

* `FreimanAffine.IsMulFreimanHom.mul_const`, `FreimanAffine.IsMulFreimanIso.mul_const`.
* `FreimanAffine.isMulFreimanHom_affine`: affine maps are Freiman homomorphisms.
* `FreimanAffine.isMulFreimanIso_of_injective`: injective homs are Freiman isomorphisms onto
  their images.
* `FreimanAffine.isAddFreimanIso_int_affine`: `x ↦ a * x + b` on `ℤ`.
-/

open Set

namespace FreimanAffine

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {A : Set α} {B B' : Set β} {f : α → β}
  {n : ℕ}

omit [CommMonoid α] in
@[to_additive]
theorem prod_map_mul_const (s : Multiset α) (f : α → β) (c : β) :
    (s.map fun x => f x * c).prod = (s.map f).prod * c ^ Multiset.card s := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

/-- Post-multiplying a Freiman homomorphism by a constant gives a Freiman homomorphism. -/
@[to_additive /-- Post-adding a constant to a Freiman homomorphism gives a Freiman
homomorphism. -/]
theorem IsMulFreimanHom.mul_const (hf : IsMulFreimanHom n A B f) (c : β)
    (hB : MapsTo (fun x => f x * c) A B') : IsMulFreimanHom n A B' fun x => f x * c where
  mapsTo := hB
  map_prod_eq_map_prod s t hsA htA hs ht h := by
    rw [prod_map_mul_const, prod_map_mul_const, hf.map_prod_eq_map_prod hsA htA hs ht h, hs, ht]

/-- Post-multiplying a Freiman isomorphism by a constant gives a Freiman isomorphism. -/
@[to_additive /-- Post-adding a constant to a Freiman isomorphism gives a Freiman
isomorphism. -/]
theorem IsMulFreimanIso.mul_const [IsRightCancelMul β] (hf : IsMulFreimanIso n A B f) (c : β)
    (hB : BijOn (fun x => f x * c) A B') : IsMulFreimanIso n A B' fun x => f x * c where
  bijOn := hB
  map_prod_eq_map_prod s t hsA htA hs ht := by
    rw [prod_map_mul_const, prod_map_mul_const, hs, ht, mul_left_inj,
      hf.map_prod_eq_map_prod hsA htA hs ht]

/-- **Affine maps are Freiman homomorphisms**: `x ↦ φ x * c` for a multiplicative hom `φ`. -/
@[to_additive /-- **Affine maps are Freiman homomorphisms**: `x ↦ φ x + c` for an additive
hom `φ`. -/]
theorem isMulFreimanHom_affine {F : Type*} [FunLike F α β] [MulHomClass F α β] (φ : F) (c : β)
    (hB : MapsTo (fun x => φ x * c) A B') : IsMulFreimanHom n A B' fun x => φ x * c :=
  IsMulFreimanHom.mul_const (MulHomClass.isMulFreimanHom φ (mapsTo_univ _ A)) c hB

/-- An injective monoid hom is a Freiman isomorphism of every order onto its image. -/
@[to_additive /-- An injective additive monoid hom is a Freiman isomorphism of every order onto
its image. -/]
theorem isMulFreimanIso_of_injective (φ : α →* β) (hφ : Function.Injective φ) (A : Set α) :
    IsMulFreimanIso n A (φ '' A) φ where
  bijOn := hφ.injOn.bijOn_image
  map_prod_eq_map_prod s t _ _ _ _ := by
    rw [← map_multiset_prod, ← map_multiset_prod, hφ.eq_iff]

/-- **Affine maps are Freiman isomorphisms**: `x ↦ φ x * c` for an injective monoid hom `φ`,
onto the image. -/
@[to_additive /-- **Affine maps are Freiman isomorphisms**: `x ↦ φ x + c` for an injective
additive monoid hom `φ`, onto the image. -/]
theorem isMulFreimanIso_affine [IsRightCancelMul β] (φ : α →* β) (hφ : Function.Injective φ)
    (c : β) (A : Set α) :
    IsMulFreimanIso n A ((fun x => φ x * c) '' A) fun x => φ x * c :=
  IsMulFreimanIso.mul_const (isMulFreimanIso_of_injective φ hφ A) c
    (Function.Injective.injOn (fun _ _ h => hφ (mul_right_cancel h))).bijOn_image

/-- The affine map `x ↦ a * x + b` on `ℤ`, with `a ≠ 0`, is a Freiman isomorphism of every
order onto its image. -/
theorem isAddFreimanIso_int_affine {a : ℤ} (ha : a ≠ 0) (b : ℤ) (A : Set ℤ) :
    IsAddFreimanIso n A ((fun x => a * x + b) '' A) fun x => a * x + b :=
  isAddFreimanIso_affine (AddMonoidHom.mulLeft a) (mul_right_injective₀ ha) b A

end FreimanAffine
