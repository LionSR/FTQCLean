/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The number of primitive polynomials over a finite field

Let `K / F` be an extension of finite fields of degree `n`, with `|K| = Q`. A *primitive element*
of `K` is a generator of the cyclic group `Kˣ`, and a *primitive polynomial* over `F` is the
minimal polynomial of a primitive element. Primitive polynomials are the feedback polynomials of
maximal-length linear feedback shift registers (m-sequences).

## Main results

* `PrimitivePolyCount.card_prim`: `K` has `φ(Q - 1)` primitive elements.
* `PrimitivePolyCount.adjoin_eq_top`: a primitive element generates `K` over `F`, so its minimal
  polynomial has degree `n`.
* `PrimitivePolyCount.orderOf_eq_of_mem_aroots`: the roots of the minimal polynomial of `a` all
  have the order of `a` (each is the image of `a` under an `F`-embedding `F⟮a⟯ → K`).
* `PrimitivePolyCount.card_image_minpoly` (**counting primitive polynomials**): there are
  `φ(Q - 1) / n` primitive polynomials of degree `n` over `F`; in the form
  `#{primitive polynomials} * n = φ(Q - 1)`.

## References

* R. Lidl, H. Niederreiter, *Finite Fields*, Cambridge University Press (1997), Theorem 3.5.
-/

open Finset Polynomial IntermediateField Module

namespace PrimitivePolyCount

variable (F K : Type*) [Field F] [Field K] [Fintype K] [Algebra F K]

/-- The primitive elements of `K`: generators of `Kˣ`. -/
noncomputable def prim : Finset K := univ.filter fun a => orderOf a = Fintype.card K - 1

variable {F K}

lemma mem_prim {a : K} : a ∈ prim K ↔ orderOf a = Fintype.card K - 1 := by
  simp [prim]

lemma ne_zero_of_mem_prim {a : K} (ha : a ∈ prim K) : a ≠ 0 := by
  rintro rfl
  rw [mem_prim, orderOf_eq_zero_iff'.2 fun n hn => by simp [zero_pow hn.ne']] at ha
  have := Fintype.one_lt_card (α := K)
  omega

lemma card_units_eq [DecidableEq K] : Fintype.card Kˣ = Fintype.card K - 1 :=
  Fintype.card_units K

/-- **`K` has `φ(Q - 1)` primitive elements.** -/
theorem card_prim : #(prim K) = Nat.totient (Fintype.card K - 1) := by
  classical
  rw [← card_units_eq, ← IsCyclic.card_orderOf_eq_totient dvd_rfl]
  symm
  refine card_bij (fun u _ => (u : K)) (fun u hu => ?_) (fun u _ v _ h => Units.ext h)
    (fun a ha => ⟨Units.mk0 a (ne_zero_of_mem_prim ha), ?_, rfl⟩)
  · rw [mem_prim, orderOf_units, ← card_units_eq]
    exact (mem_filter.1 hu).2
  · rw [mem_filter, ← orderOf_units, card_units_eq]
    exact ⟨mem_univ _, mem_prim.1 ha⟩

/-- A primitive element generates `K` over `F`. -/
theorem adjoin_eq_top {a : K} (ha : a ∈ prim K) : F⟮a⟯ = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  by_cases hx : x = 0
  · rw [hx]; exact zero_mem _
  let u := Units.mk0 a (ne_zero_of_mem_prim ha)
  have hu : Subgroup.zpowers u = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, card_units_eq, ← orderOf_units]
    exact mem_prim.1 ha
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hu ▸ Subgroup.mem_top (Units.mk0 x hx))
  have : x = a ^ k := by
    have := congrArg Units.val hk
    rw [Units.val_zpow_eq_zpow_val] at this
    exact this.symm
  rw [this]
  exact zpow_mem (mem_adjoin_simple_self F a) k

omit [Fintype K] in
lemma isIntegral [Finite K] (a : K) : IsIntegral F a := by
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  exact Algebra.IsIntegral.isIntegral a

/-- The minimal polynomial of a primitive element has degree `[K : F]`. -/
theorem natDegree_minpoly {a : K} (ha : a ∈ prim K) :
    (minpoly F a).natDegree = finrank F K := by
  rw [← adjoin.finrank (isIntegral a), adjoin_eq_top ha, finrank_top']

omit [Fintype K] in
/-- The roots of the minimal polynomial of `a` have the order of `a`. -/
theorem orderOf_eq_of_mem_aroots [Finite K] {a b : K} (hb : b ∈ (minpoly F a).aroots K) :
    orderOf b = orderOf a := by
  let φ := (algHomAdjoinIntegralEquiv F (isIntegral a)).symm ⟨b, hb⟩
  have hφ : φ (AdjoinSimple.gen F a) = b := algHomAdjoinIntegralEquiv_symm_apply_gen F _ _
  rw [← hφ]
  exact (orderOf_injective φ.toRingHom.toMonoidHom φ.toRingHom.injective _).trans
    (orderOf_injective (F⟮a⟯.val.toRingHom.toMonoidHom) Subtype.val_injective _).symm

open Classical in
/-- The primitive elements with the same minimal polynomial as a primitive `a` are the roots of
that polynomial. -/
theorem filter_minpoly_eq {a : K} (ha : a ∈ prim K) :
    (prim K).filter (fun b => minpoly F b = minpoly F a) = ((minpoly F a).aroots K).toFinset := by
  ext b
  rw [mem_filter, Multiset.mem_toFinset, mem_aroots]
  constructor
  · rintro ⟨_, hb⟩
    exact ⟨minpoly.ne_zero (isIntegral a), hb ▸ minpoly.aeval F b⟩
  · intro hb
    refine ⟨?_, (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (isIntegral a)) hb.2
      (minpoly.monic (isIntegral a))).symm⟩
    rw [mem_prim, orderOf_eq_of_mem_aroots (mem_aroots.2 hb)]
    exact mem_prim.1 ha

open Classical in
/-- The minimal polynomial of a primitive element has `[K : F]` distinct roots in `K`. -/
theorem card_aroots {a : K} (ha : a ∈ prim K) :
    #((minpoly F a).aroots K).toFinset = finrank F K := by
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have hsep : (minpoly F a).Separable := Algebra.IsSeparable.isSeparable F a
  have hspl := Normal.splits (IsGalois.to_normal (F := F) (E := K)) a
  have := card_rootSet_eq_natDegree hsep hspl
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe] at this
  rw [this, natDegree_minpoly ha]

open Classical in
/-- **Counting primitive polynomials.** The number of primitive polynomials over `F` of degree
`n = [K : F]`, times `n`, is `φ(|K| - 1)`. -/
theorem card_image_minpoly :
    #((prim K).image (minpoly F)) * finrank F K = Nat.totient (Fintype.card K - 1) := by
  rw [← card_prim, card_eq_sum_card_image (minpoly F) (prim K)]
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hf
  rw [filter_minpoly_eq ha, card_aroots ha]

end PrimitivePolyCount
