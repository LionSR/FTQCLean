/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Principal.Koszul

/-!
# When `𝔽₂[G]` is a principal ideal ring

`𝔽₂[G]` is a principal ideal ring iff `G` has at most two elements of order dividing two.
-/

open Finset Matrix Module

namespace Tricycle

/-! ### Part 3: Principal ideal ring characterization for `𝔽₂[G]` -/

section RingStructure

/-- Peirce summand `{x : A // e * x = x}` associated to an idempotent `e` in a commutative ring. -/
@[ext]
structure PeirceRing {A : Type*} [CommRing A] (e : A) where
  val : A
  idem_mul : e * val = val

@[instance_reducible]
def peirceRingCommRing {A : Type*} [CommRing A] {e : A} (he : e * e = e) :
    CommRing (PeirceRing e) where
  zero := ⟨0, mul_zero e⟩
  one := ⟨e, he⟩
  add x y := ⟨x.val + y.val, by rw [mul_add, x.idem_mul, y.idem_mul]⟩
  neg x := ⟨-x.val, by rw [mul_neg, x.idem_mul]⟩
  mul x y := ⟨x.val * y.val, by rw [← mul_assoc, x.idem_mul]⟩
  nsmul n x := ⟨n • x.val, by
    rw [nsmul_eq_mul, ← mul_assoc, mul_comm e (n : A), mul_assoc, x.idem_mul]⟩
  zsmul n x := ⟨n • x.val, by
    rw [zsmul_eq_mul, ← mul_assoc, mul_comm e (n : A), mul_assoc, x.idem_mul]⟩
  add_assoc x y z := PeirceRing.ext (add_assoc x.val y.val z.val)
  zero_add x := PeirceRing.ext (zero_add x.val)
  add_zero x := PeirceRing.ext (add_zero x.val)
  nsmul_zero x := PeirceRing.ext (zero_nsmul x.val)
  nsmul_succ n x := PeirceRing.ext (succ_nsmul x.val n)
  zsmul_zero' x := PeirceRing.ext (zero_zsmul x.val)
  zsmul_succ' n x := PeirceRing.ext (by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := PeirceRing.ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel x := PeirceRing.ext (neg_add_cancel x.val)
  add_comm x y := PeirceRing.ext (add_comm x.val y.val)
  mul_assoc x y z := PeirceRing.ext (mul_assoc x.val y.val z.val)
  one_mul x := PeirceRing.ext x.idem_mul
  mul_one x := PeirceRing.ext (by change x.val * e = x.val; rw [mul_comm, x.idem_mul])
  left_distrib x y z := PeirceRing.ext (left_distrib x.val y.val z.val)
  right_distrib x y z := PeirceRing.ext (right_distrib x.val y.val z.val)
  zero_mul x := PeirceRing.ext (zero_mul x.val)
  mul_zero x := PeirceRing.ext (mul_zero x.val)
  mul_comm x y := PeirceRing.ext (mul_comm x.val y.val)

/-- Peirce decomposition `A ≃+* PeirceRing e × PeirceRing (1 - e)` for an idempotent `e`. -/
def peirceRingEquiv {A : Type*} [CommRing A] {e : A} (he : e * e = e) :
    letI : CommRing (PeirceRing e) := peirceRingCommRing he
    letI : CommRing (PeirceRing (1 - e)) := peirceRingCommRing (by
      calc
        (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
        _ = 1 - 2 * e + e := by rw [he]
        _ = 1 - e := by ring)
    A ≃+* PeirceRing e × PeirceRing (1 - e) := by
  let he' : (1 - e) * (1 - e) = 1 - e := by
    grind
  letI : CommRing (PeirceRing e) := peirceRingCommRing he
  letI : CommRing (PeirceRing (1 - e)) := peirceRingCommRing he'
  have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h1e : (1 - e) * e = 0 := by rw [mul_comm, he1]
  refine
    { toFun := fun a =>
        (⟨e * a, by rw [← mul_assoc, he]⟩, ⟨(1 - e) * a, by rw [← mul_assoc, he']⟩)
      invFun := fun p => p.1.val + p.2.val
      left_inv := fun a => by dsimp only; ring
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        refine Prod.ext ?_ ?_
        · change (⟨e * (x + y), _⟩ : PeirceRing e) = ⟨x, hx⟩
          congr 1
          grind
        · change (⟨(1 - e) * (x + y), _⟩ : PeirceRing (1 - e)) = ⟨y, hy⟩
          congr 1
          grind
      map_mul' := fun a b => by
        refine Prod.ext ?_ ?_
        · change (⟨e * (a * b), _⟩ : PeirceRing e) = ⟨(e * a) * (e * b), _⟩
          congr 1
          grind
        · change (⟨(1 - e) * (a * b), _⟩ : PeirceRing (1 - e)) = ⟨((1 - e) * a) * ((1 - e) * b), _⟩
          congr 1
          grind
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_
        · change (⟨e * (a + b), _⟩ : PeirceRing e) = ⟨e * a + e * b, _⟩
          congr 1; ring
        · change (⟨(1 - e) * (a + b), _⟩ : PeirceRing (1 - e)) = ⟨(1 - e) * a + (1 - e) * b, _⟩
          congr 1; ring }

/-- Product of two commutative principal ideal rings is a principal ideal ring. -/
theorem isPrincipalIdealRing_prod {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsPrincipalIdealRing R₁] [IsPrincipalIdealRing R₂] :
    IsPrincipalIdealRing (R₁ × R₂) := by
  constructor
  intro I
  obtain ⟨g₁, hg₁⟩ := (IsPrincipalIdealRing.principal (I.map (RingHom.fst R₁ R₂))).principal
  obtain ⟨g₂, hg₂⟩ := (IsPrincipalIdealRing.principal (I.map (RingHom.snd R₁ R₂))).principal
  have hg₁_mem : g₁ ∈ I.map (RingHom.fst R₁ R₂) := by
    rw [hg₁]; exact Ideal.subset_span (Set.mem_singleton g₁)
  have hg₂_mem : g₂ ∈ I.map (RingHom.snd R₁ R₂) := by
    rw [hg₂]; exact Ideal.subset_span (Set.mem_singleton g₂)
  have hmem_fst : (g₁, (0 : R₂)) ∈ I := by
    obtain ⟨⟨a, b⟩, habI, hab1⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.fst R₁ R₂)
      Prod.fst_surjective).1 hg₁_mem
    dsimp at hab1
    subst hab1
    have h1 : ((1 : R₁), (0 : R₂)) * (a, b) ∈ I := I.mul_mem_left _ habI
    simpa using h1
  have hmem_snd : ((0 : R₁), g₂) ∈ I := by
    obtain ⟨⟨a, b⟩, habI, hab2⟩ := (Ideal.mem_map_iff_of_surjective (RingHom.snd R₁ R₂)
      Prod.snd_surjective).1 hg₂_mem
    dsimp at hab2
    subst hab2
    have h1 : ((0 : R₁), (1 : R₂)) * (a, b) ∈ I := I.mul_mem_left _ habI
    simpa using h1
  refine ⟨⟨(g₁, g₂), ?_⟩⟩
  apply le_antisymm
  · intro ⟨x, y⟩ hxy
    have hx : x ∈ Ideal.span {g₁} := by
      change x ∈ R₁ ∙ g₁; rw [← hg₁]; exact Ideal.mem_map_of_mem _ hxy
    have hy : y ∈ Ideal.span {g₂} := by
      change y ∈ R₂ ∙ g₂; rw [← hg₂]; exact Ideal.mem_map_of_mem _ hxy
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.1 hx
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton.1 hy
    rw [Ideal.mem_span_singleton]
    refine ⟨(r₁, r₂), Prod.ext hr₁ hr₂⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have hsum : (g₁, (0 : R₂)) + ((0 : R₁), g₂) = (g₁, g₂) := by simp
    rw [← hsum]
    exact I.add_mem hmem_fst hmem_snd

/-- Coefficient formula for products in `AddMonoidAlgebra R M` over a finite abelian group `M`. -/
private theorem addMonoidAlgebra_mul_coeff {R M : Type*} [CommRing R] [AddCommGroup M]
    [Fintype M] [DecidableEq M] (u v : AddMonoidAlgebra R M) (m : M) :
    (u * v).coeff m = ∑ x : M, ∑ y : M, if x + y = m then u.coeff x * v.coeff y else 0 := by
  have hu := AddMonoidAlgebra.sum_coeff_single u
  have hv := AddMonoidAlgebra.sum_coeff_single v
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hu hv
  conv_lhs => rw [← hu, ← hv, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Functoriality of `AddMonoidAlgebra · M` with respect to ring equivalences of coefficients. -/
noncomputable def addMonoidAlgebraCoeffEquiv {A B M : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Fintype M] (e : A ≃+* B) :
    AddMonoidAlgebra A M ≃+* AddMonoidAlgebra B M := by
  classical
  refine
    { toFun := fun r => ∑ m : M, AddMonoidAlgebra.single m (e (r.coeff m))
      invFun := fun s => ∑ m : M, AddMonoidAlgebra.single m (e.symm (s.coeff m))
      left_inv := fun r => by
        ext m
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      right_inv := fun s => by
        ext m
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      map_add' := fun r₁ r₂ => by
        ext m
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finset.sum_add_distrib]
      map_mul' := fun r₁ r₂ => by
        ext m
        have hl : (∑ x : M, AddMonoidAlgebra.single x (e ((r₁ * r₂).coeff x))).coeff m =
            e ((r₁ * r₂).coeff m) := by
          simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [hl, addMonoidAlgebra_mul_coeff, addMonoidAlgebra_mul_coeff, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x + y = m
        · simp [hxy, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
        · simp [hxy] }

/-- Product splitting
`AddMonoidAlgebra (A₁ × A₂) M ≃+* AddMonoidAlgebra A₁ M × AddMonoidAlgebra A₂ M`. -/
noncomputable def addMonoidAlgebraProdCoeffEquiv {A₁ A₂ M : Type*} [CommRing A₁]
    [CommRing A₂] [AddCommGroup M] [Fintype M] :
    AddMonoidAlgebra (A₁ × A₂) M ≃+* AddMonoidAlgebra A₁ M × AddMonoidAlgebra A₂ M := by
  classical
  refine
    { toFun := fun r =>
        (∑ m : M, AddMonoidAlgebra.single m (r.coeff m).1,
         ∑ m : M, AddMonoidAlgebra.single m (r.coeff m).2)
      invFun := fun p => ∑ m : M, AddMonoidAlgebra.single m (p.1.coeff m, p.2.coeff m)
      left_inv := fun r => by
        ext m
        · simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        · simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      right_inv := fun ⟨s₁, s₂⟩ => by
        refine Prod.ext ?_ ?_ <;> (ext m; simp [AddMonoidAlgebra.coeff_sum,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply])
      map_add' := fun r₁ r₂ => by
        refine Prod.ext ?_ ?_ <;> (ext m; simp [AddMonoidAlgebra.coeff_sum,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_add_distrib])
      map_mul' := fun r₁ r₂ => by
        refine Prod.ext ?_ ?_
        · ext m
          change (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).1).coeff m =
            ((∑ x : M, AddMonoidAlgebra.single x (r₁.coeff x).1) *
              (∑ x : M, AddMonoidAlgebra.single x (r₂.coeff x).1)).coeff m
          have hl : (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).1).coeff m =
              ((r₁ * r₂).coeff m).1 := by
            simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [hl, addMonoidAlgebra_mul_coeff r₁ r₂ m, addMonoidAlgebra_mul_coeff]
          change (AddMonoidHom.fst A₁ A₂) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x + y = m
          · simp [hxy, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
          · simp [hxy]
        · ext m
          change (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).2).coeff m =
            ((∑ x : M, AddMonoidAlgebra.single x (r₁.coeff x).2) *
              (∑ x : M, AddMonoidAlgebra.single x (r₂.coeff x).2)).coeff m
          have hl : (∑ x : M, AddMonoidAlgebra.single x ((r₁ * r₂).coeff x).2).coeff m =
              ((r₁ * r₂).coeff m).2 := by
            simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          rw [hl, addMonoidAlgebra_mul_coeff r₁ r₂ m, addMonoidAlgebra_mul_coeff]
          change (AddMonoidHom.snd A₁ A₂) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x + y = m
          · simp [hxy, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
          · simp [hxy] }

/-- Currying equivalence
`AddMonoidAlgebra R (G₁ × G₂) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R G₂) G₁`. -/
noncomputable def addMonoidAlgebraProdGroupEquiv {R G₁ G₂ : Type*} [CommRing R]
    [AddCommGroup G₁] [AddCommGroup G₂] [Fintype G₁] [Fintype G₂] :
    AddMonoidAlgebra R (G₁ × G₂) ≃+* AddMonoidAlgebra (AddMonoidAlgebra R G₂) G₁ := by
  classical
  refine
    { toFun := fun r =>
        ∑ g₁ : G₁, AddMonoidAlgebra.single g₁
          (∑ g₂ : G₂, AddMonoidAlgebra.single g₂ (r.coeff (g₁, g₂)))
      invFun := fun s =>
        ∑ p : G₁ × G₂, AddMonoidAlgebra.single p ((s.coeff p.1).coeff p.2)
      left_inv := fun r => by
        ext ⟨g₁, g₂⟩
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      right_inv := fun s => by
        ext g₁ g₂
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      map_add' := fun r₁ r₂ => by
        ext g₁ g₂
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          Finset.sum_add_distrib]
      map_mul' := fun r₁ r₂ => by
        ext g₁ g₂
        have hl : ((∑ x : G₁, AddMonoidAlgebra.single x
            (∑ y : G₂, AddMonoidAlgebra.single y ((r₁ * r₂).coeff (x, y)))).coeff g₁).coeff g₂ =
            (r₁ * r₂).coeff (g₁, g₂) := by
          simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rw [hl, addMonoidAlgebra_mul_coeff r₁ r₂ (g₁, g₂), addMonoidAlgebra_mul_coeff _ _ g₁]
        have hr_step : ∀ x₁ y₁ : G₁,
            ((if x₁ + y₁ = g₁ then
              (∑ g : G₁, AddMonoidAlgebra.single g
                (∑ h : G₂, AddMonoidAlgebra.single h (r₁.coeff (g, h)))).coeff x₁ *
              (∑ g : G₁, AddMonoidAlgebra.single g
                (∑ h : G₂, AddMonoidAlgebra.single h (r₂.coeff (g, h)))).coeff y₁
            else 0)).coeff g₂ =
            ∑ x₂ : G₂, ∑ y₂ : G₂,
              if x₁ + y₁ = g₁ ∧ x₂ + y₂ = g₂ then
                r₁.coeff (x₁, x₂) * r₂.coeff (y₁, y₂)
              else 0 := fun x₁ y₁ => by
          by_cases h1 : x₁ + y₁ = g₁
          · simp only [h1, ↓reduceIte, true_and]
            rw [addMonoidAlgebra_mul_coeff]
            refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₂ _ => ?_
            split_ifs
            · simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            · rfl
          · simp [h1]
        have hpush : ∀ f : G₁ → G₁ → AddMonoidAlgebra R G₂,
            (∑ x₁ : G₁, ∑ y₁ : G₁, f x₁ y₁).coeff g₂ =
              ∑ x₁ : G₁, ∑ y₁ : G₁, (f x₁ y₁).coeff g₂ := fun f => by
          simp [AddMonoidAlgebra.coeff_sum]
        rw [hpush]
        rw [Fintype.sum_prod_type]
        trans ∑ x₁ : G₁, ∑ y₁ : G₁, ∑ x₂ : G₂, ∑ y₂ : G₂,
            if x₁ + y₁ = g₁ ∧ x₂ + y₂ = g₂ then r₁.coeff (x₁, x₂) * r₂.coeff (y₁, y₂) else 0
        · refine Finset.sum_congr rfl fun x₁ _ => ?_
          trans ∑ x₂ : G₂, ∑ y₁ : G₁, ∑ y₂ : G₂,
              if x₁ + y₁ = g₁ ∧ x₂ + y₂ = g₂ then r₁.coeff (x₁, x₂) * r₂.coeff (y₁, y₂) else 0
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            simp [Prod.mk_add_mk, Prod.mk.injEq]
          · rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
          exact (hr_step x₁ y₁).symm }

/-- For any field `K` and finite cyclic additive group `C`, `AddMonoidAlgebra K C` is a principal
ideal ring (as a quotient of `Polynomial K`). -/
theorem isPrincipalIdealRing_addMonoidAlgebra_of_field_of_isAddCyclic
    {K C : Type*} [Field K] [AddCommGroup C] [Finite C] [IsAddCyclic C] :
    IsPrincipalIdealRing (AddMonoidAlgebra K C) := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨g₀, hg₀⟩ := IsAddCyclic.exists_zsmul_surjective (G := C)
  let φ : Polynomial K →+* AddMonoidAlgebra K C :=
    Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (AddMonoidAlgebra.single g₀ (1 : K))
  have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single g₀ (1 : K)) ^ n =
      AddMonoidAlgebra.single (n • g₀) (1 : K) := fun n => by
    induction n with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]
  have hmon : ∀ (n : ℕ) (a : K), φ (Polynomial.monomial n a) =
      AddMonoidAlgebra.single (n • g₀) a := fun n a => by
    change Polynomial.eval₂ AddMonoidAlgebra.singleZeroRingHom
      (AddMonoidAlgebra.single g₀ (1 : K)) (Polynomial.monomial n a) = _
    rw [Polynomial.eval₂_monomial, hpow]
    change AddMonoidAlgebra.single (0 : C) a * AddMonoidAlgebra.single (n • g₀) (1 : K) = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have hnat : ∀ c : C, ∃ n : ℕ, n • g₀ = c := fun c => by
    obtain ⟨k, rfl⟩ := hg₀ c
    let N : ℕ := Fintype.card C
    have hN : 0 < N := Fintype.card_pos
    have hNg : (N : ℤ) • g₀ = 0 := by
      rw [natCast_zsmul]; exact card_nsmul_eq_zero
    let r : ℤ := k % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hN.ne')
    refine ⟨r.toNat, ?_⟩
    have hmod : k = (N : ℤ) * (k / (N : ℤ)) + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
    have hrz : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    rw [← natCast_zsmul, hrz]
    calc
      r • g₀ = ((N : ℤ) * (k / (N : ℤ))) • g₀ + r • g₀ := by
        rw [mul_comm, mul_zsmul, hNg, zsmul_zero, zero_add]
      _ = ((N : ℤ) * (k / (N : ℤ)) + r) • g₀ := (add_zsmul _ _ _).symm
      _ = k • g₀ := by rw [← hmod]
  have hsurj : Function.Surjective φ := fun s => by
    let idx : C → ℕ := fun c => Classical.choose (hnat c)
    have hidx : ∀ c : C, idx c • g₀ = c := fun c => Classical.choose_spec (hnat c)
    refine ⟨∑ c : C, Polynomial.monomial (idx c) (s.coeff c), ?_⟩
    rw [map_sum]
    have hs := AddMonoidAlgebra.sum_coeff_single s
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hs
    conv_rhs => rw [← hs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hmon, hidx]
  exact IsPrincipalIdealRing.of_surjective φ hsurj

/-- A finite abelian 2-group whose 2-torsion subgroup has size at most `2` is cyclic. -/
theorem isAddCyclic_of_twoPower_of_twoTorsion_le_two {H : Type*} [AddCommGroup H]
    [Fintype H] [DecidableEq H] {e : ℕ} (hexp : ∀ g : H, (2 ^ e) • g = 0)
    (h2 : Fintype.card {g : H // g + g = 0} ≤ 2) : IsAddCyclic H := by
  classical
  have hord_pow : ∀ g : H, ∃ k : ℕ, addOrderOf g = 2 ^ k := fun g => by
    obtain ⟨k, -, hk⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero (hexp g))
    exact ⟨k, hk⟩
  obtain ⟨x, -, hx_max⟩ := Finset.exists_max_image (Finset.univ : Finset H) addOrderOf
    Finset.univ_nonempty
  set S : AddSubgroup H := AddSubgroup.zmultiples x
  by_contra hnotcyc
  have hex_out : (Finset.univ.filter (fun g : H => g ∉ S)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ g : H, g ∈ S := fun g => by
      by_contra hnotin
      have : g ∈ Finset.univ.filter (fun g : H => g ∉ S) := by simp [hnotin]
      rw [hemp] at this
      exact Finset.notMem_empty g this
    exact hnotcyc ⟨⟨x, fun g => hall g⟩⟩
  obtain ⟨y, hy_mem, hy_min⟩ := Finset.exists_min_image _ addOrderOf hex_out
  have hy_not : y ∉ S := (Finset.mem_filter.1 hy_mem).2
  have hy_ne : y ≠ 0 := fun h => hy_not (h ▸ S.zero_mem)
  obtain ⟨r, hr⟩ := hord_pow y
  obtain ⟨s, hs⟩ := hord_pow x
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr
    have h1y : (1 : ℕ) • y = 0 := by rw [← hr, addOrderOf_nsmul_eq_zero]
    rw [one_nsmul] at h1y
    exact hy_ne h1y
  have hrs : r ≤ s := by
    have hle : addOrderOf y ≤ addOrderOf x := hx_max y (Finset.mem_univ y)
    rw [hr, hs] at hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
  have hs_pos : 1 ≤ s := le_trans hr_pos hrs
  have h2y_ord : addOrderOf (2 • y) = 2 ^ (r - 1) := by
    have h1 : 2 ^ (r - 1) • (2 • y) = 0 := by
      rw [← mul_nsmul', ← pow_succ, Nat.sub_add_cancel hr_pos, ← hr, addOrderOf_nsmul_eq_zero]
    have hdvd : addOrderOf (2 • y) ∣ 2 ^ (r - 1) := addOrderOf_dvd_of_nsmul_eq_zero h1
    have hdvd2 : 2 ^ r ∣ 2 * addOrderOf (2 • y) := by
      rw [← hr]
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero]
    have hle1 : addOrderOf (2 • y) ≤ 2 ^ (r - 1) := Nat.le_of_dvd (by positivity) hdvd
    have hle2 : 2 ^ (r - 1) ≤ addOrderOf (2 • y) := by
      have : 2 * 2 ^ (r - 1) ∣ 2 * addOrderOf (2 • y) := by
        simpa [← pow_succ', Nat.sub_add_cancel hr_pos] using hdvd2
      exact Nat.le_of_dvd (addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite _))
        (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) this)
    omega
  have h2y_lt : addOrderOf (2 • y) < addOrderOf y := by
    rw [h2y_ord, hr]
    exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
  have h2y_in : 2 • y ∈ S := by
    by_contra h2not
    have hle := hy_min (2 • y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2not⟩)
    omega
  obtain ⟨k, hk⟩ := h2y_in
  dsimp only at hk
  have h2k : (2 : ℤ) ∣ k := by
    have hzero : ((2 ^ (s - 1) : ℕ) : ℤ) • (2 • y) = 0 := by
      rw [natCast_zsmul, ← mul_nsmul', ← pow_succ, Nat.sub_add_cancel hs_pos]
      have hdvd : addOrderOf y ∣ 2 ^ s := by
        rw [hr]; exact Nat.pow_dvd_pow 2 hrs
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
    rw [← hk, ← mul_zsmul] at hzero
    have hdvd : (addOrderOf x : ℤ) ∣ ((2 ^ (s - 1) : ℕ) : ℤ) * k :=
      addOrderOf_dvd_iff_zsmul_eq_zero.2 hzero
    rw [hs] at hdvd
    have hpow_eq : ((2 ^ s : ℕ) : ℤ) = ((2 ^ (s - 1) : ℕ) : ℤ) * 2 := by
      push_cast
      rw [← pow_succ, Nat.sub_add_cancel hs_pos]
    rw [hpow_eq] at hdvd
    exact Int.dvd_of_mul_dvd_mul_left (by positivity : ((2 ^ (s - 1) : ℕ) : ℤ) ≠ 0) hdvd
  obtain ⟨l, rfl⟩ := h2k
  let z : H := y - l • x
  have hz_not : z ∉ S := fun hz => by
    have hyl : y = z + l • x := by dsimp [z]; abel
    exact hy_not (hyl ▸ S.add_mem hz ⟨l, rfl⟩)
  have hz_ne : z ≠ 0 := fun h => hz_not (h ▸ S.zero_mem)
  have hz2 : z + z = 0 := by
    calc
      z + z = 2 • y - (2 * l) • x := by
        dsimp [z]
        rw [two_nsmul, mul_zsmul, two_zsmul]
        abel
      _ = 0 := by rw [hk, sub_self]
  let w : H := (2 ^ (s - 1)) • x
  have hw_in : w ∈ S := ⟨(2 ^ (s - 1) : ℕ), by dsimp [w]; exact natCast_zsmul x _⟩
  have hw_ne : w ≠ 0 := fun h => by
    have hdvd : addOrderOf x ∣ 2 ^ (s - 1) := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hs] at hdvd
    have hle := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ (s - 1) < 2 ^ s := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    omega
  have hw2 : w + w = 0 := by
    calc
      w + w = (2 ^ s) • x := by
        dsimp [w]
        rw [← two_nsmul, ← mul_nsmul', ← pow_succ', Nat.sub_add_cancel hs_pos]
      _ = 0 := by rw [← hs, addOrderOf_nsmul_eq_zero]
  have hwz : w ≠ z := fun h => hz_not (h ▸ hw_in)
  let t0 : {g : H // g + g = 0} := ⟨0, add_zero 0⟩
  let tw : {g : H // g + g = 0} := ⟨w, hw2⟩
  let tz : {g : H // g + g = 0} := ⟨z, hz2⟩
  have hcard3 : ({t0, tw, tz} : Finset {g : H // g + g = 0}).card = 3 := by
    have h0w : t0 ≠ tw := fun h => hw_ne (congrArg Subtype.val h).symm
    have h0z : t0 ≠ tz := fun h => hz_ne (congrArg Subtype.val h).symm
    have hwz' : tw ≠ tz := fun h => hwz (congrArg Subtype.val h)
    simp [Finset.card_insert_of_notMem, h0w, h0z, hwz']
  have hle3 : 3 ≤ Fintype.card {g : H // g + g = 0} := by
    rw [← hcard3]
    exact Finset.card_le_univ _
  omega

/-- Primary 2-part vs odd-part splitting of any finite abelian group `G`:
`G ≃+ G₂ × G_odd` where `(2 ^ e) • x = 0` on `G₂` and `Odd (Nat.card G_odd)`. -/
theorem exists_twoPart_oddPart_equiv (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (e : ℕ) (G2 Godd : AddSubgroup G),
      Nonempty (G ≃+ G2 × Godd) ∧
      (∀ x : G2, (2 ^ e) • x = 0) ∧
      Odd (Nat.card Godd) := by
  classical
  have := Fintype.ofFinite G
  let n : ℕ := Fintype.card G
  let e : ℕ := n.factorization 2
  let p : ℕ := 2 ^ e
  let m : ℕ := n / p
  have hp_dvd : p ∣ n := Nat.ordProj_dvd n 2
  have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
  have h2_ndvd_m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two Fintype.card_ne_zero
  have hm_odd : Odd m := Nat.odd_iff.2 (by omega)
  have hcop : Nat.Coprime p m :=
    Nat.Coprime.pow_left e (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.2 h2_ndvd_m)
  let G2 : AddSubgroup G :=
    { carrier := {g | p • g = 0}
      zero_mem' := nsmul_zero p
      add_mem' := fun {x y} hx hy => by
        change p • (x + y) = 0
        rw [nsmul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        change p • (-x) = 0
        rw [smul_neg, hx, neg_zero] }
  let Godd : AddSubgroup G :=
    { carrier := {g | m • g = 0}
      zero_mem' := nsmul_zero m
      add_mem' := fun {x y} hx hy => by
        change m • (x + y) = 0
        rw [nsmul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        change m • (-x) = 0
        rw [smul_neg, hx, neg_zero] }
  let a : ℤ := Nat.gcdA p m
  let b : ℤ := Nat.gcdB p m
  have hbez : (p : ℤ) * a + (m : ℤ) * b = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at hg
    simpa [a, b] using hg.symm
  have hng : ∀ g : G, n • g = 0 := fun g => card_nsmul_eq_zero
  have hmem2 : ∀ g : G, ((m : ℤ) * b) • g ∈ G2 := fun g => by
    change p • (((m : ℤ) * b) • g) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    calc
      ((p : ℤ) * ((m : ℤ) * b)) • g = (b * (n : ℤ)) • g := by
        congr 1; rw [← hpm]; push_cast; ring
      _ = b • ((n : ℤ) • g) := mul_zsmul g b (n : ℤ)
      _ = 0 := by rw [natCast_zsmul, hng, zsmul_zero]
  have hmemO : ∀ g : G, ((p : ℤ) * a) • g ∈ Godd := fun g => by
    change m • (((p : ℤ) * a) • g) = 0
    rw [← natCast_zsmul, ← mul_zsmul]
    calc
      ((m : ℤ) * ((p : ℤ) * a)) • g = (a * (n : ℤ)) • g := by
        congr 1; rw [← hpm]; push_cast; ring
      _ = a • ((n : ℤ) • g) := mul_zsmul g a (n : ℤ)
      _ = 0 := by rw [natCast_zsmul, hng, zsmul_zero]
  let eqG : G ≃+ G2 × Godd :=
    { toFun := fun g => (⟨((m : ℤ) * b) • g, hmem2 g⟩, ⟨((p : ℤ) * a) • g, hmemO g⟩)
      invFun := fun q => q.1.val + q.2.val
      left_inv := fun g => by
        dsimp only
        rw [← add_zsmul, add_comm, hbez, one_zsmul]
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        have hx' : (p : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hx
        have hy' : (m : ℤ) • y = 0 := by rw [natCast_zsmul]; exact hy
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ((m : ℤ) * b) • (x + y) = x
          rw [zsmul_add, show ((m : ℤ) * b) • y = b • ((m : ℤ) • y) by
            rw [mul_comm, mul_zsmul], hy', zsmul_zero, add_zero]
          have hmb : (m : ℤ) * b = 1 - (p : ℤ) * a := by linarith
          rw [hmb, sub_zsmul, one_zsmul, show ((p : ℤ) * a) • x = a • ((p : ℤ) • x) by
            rw [mul_comm, mul_zsmul], hx', zsmul_zero]
          abel
        · change ((p : ℤ) * a) • (x + y) = y
          rw [zsmul_add, show ((p : ℤ) * a) • x = a • ((p : ℤ) • x) by
            rw [mul_comm, mul_zsmul], hx', zsmul_zero, zero_add]
          have hpa : (p : ℤ) * a = 1 - (m : ℤ) * b := by linarith
          rw [hpa, sub_zsmul, one_zsmul, show ((m : ℤ) * b) • y = b • ((m : ℤ) • y) by
            rw [mul_comm, mul_zsmul], hy', zsmul_zero]
          abel
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> exact zsmul_add _ _ _ }
  have hGodd_odd : Odd (Nat.card Godd) := by
    rw [Nat.card_eq_fintype_card]
    by_contra hnot
    have h2dvd : 2 ∣ Fintype.card Godd := by
      rw [Nat.not_odd_iff_even] at hnot
      exact even_iff_two_dvd.1 hnot
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card 2 h2dvd
    have h2y : 2 • y = 0 := by rw [← hy, addOrderOf_nsmul_eq_zero]
    have hmy : m • y = 0 := Subtype.ext (by change m • y.val = 0; exact y.property)
    obtain ⟨k, hk⟩ := hm_odd
    have hy0 : y = 0 := by
      have : (2 * k + 1) • y = 0 := by rw [← hk]; exact hmy
      rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul', h2y, nsmul_zero, zero_add] at this
      exact this
    rw [hy0, addOrderOf_zero] at hy
    omega
  refine ⟨e, G2, Godd, ⟨eqG⟩, fun x => Subtype.ext (by change p • x.val = 0; exact x.property),
    hGodd_odd⟩

/-- A ring property preserved by isomorphisms and binary products, which holds for subsingleton
rings, is preserved by finite products. -/
private theorem prop_pi.{u} (P : ∀ (R : Type u) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type u} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type u} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type u} [CommRing R] [Subsingleton R], P R)
    (ι : Type u) [Finite ι] :
    ∀ (R : ι → Type u) [∀ i, CommRing (R i)], (∀ i, P (R i)) → P (∀ i, R i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro R _ h
    exact hEquiv (RingEquiv.piCongrLeft' R e.symm).symm (ih (fun a => R (e a)) fun a => h _)
  | h_empty => intro R _ _; exact hSubsing
  | h_option ih =>
    intro R _ h
    exact hEquiv RingEquiv.piOptionEquivProd.symm (hProd (h none) (ih _ fun a => h _))

/-- A reduction to fields: a property preserved by isomorphisms and binary products, which holds
for subsingleton rings and for fields of characteristic two, holds for every Artinian von Neumann
regular ring of characteristic two. Such a ring is a finite product of fields. -/
theorem prop_of_isArtinian_of_isVNRegular.{u} (P : ∀ (R : Type u) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type u} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type u} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type u} [CommRing R] [Subsingleton R], P R)
    (A : Type u) [CommRing A] [IsArtinianRing A] (h2 : (2 : A) = 0)
    (hvn : ∀ a : A, IsVNRegular a)
    (hField : ∀ {K : Type u} [Field K], (2 : K) = 0 → P K) : P A := by
  have : IsReduced A := ⟨fun x ⟨n, hn⟩ => by
    obtain ⟨q, hq⟩ := hvn x
    have h : ∀ m : ℕ, x ^ (m + 1) * q ^ m = x := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        calc x ^ (m + 1 + 1) * q ^ (m + 1) = x ^ (m + 1) * q ^ m * (x * q) := by ring
          _ = x := by rw [ih, ← mul_assoc, mul_right_comm, hq]
    rw [← h n, pow_succ, hn, zero_mul, zero_mul]⟩
  refine hEquiv (IsArtinianRing.equivPi A).symm.toRingEquiv
    (prop_pi P hEquiv hProd hSubsing _ _ fun I => ?_)
  let := Ideal.Quotient.field I.asIdeal
  exact hField (by simpa only [map_ofNat, map_zero] using congrArg (Ideal.Quotient.mk I.asIdeal) h2)

/-- Structural decomposition principle for `𝔽₂[G]` with cyclic Sylow 2-subgroup:
any ring property `P` preserved by ring equivalences and finite products, holding for subsingleton
rings and for `AddMonoidAlgebra K C` whenever `K` is a characteristic-2 field and `C` is a finite
cyclic 2-group (`(2 ^ e) • g = 0`), holds for `AddMonoidAlgebra F2 G` whenever
`Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem prop_addMonoidAlgebra_of_twoTorsion_le_two.{u}
    (P : ∀ (R : Type u) [CommRing R], Prop)
    (hEquiv : ∀ {R S : Type u} [CommRing R] [CommRing S], R ≃+* S → P R → P S)
    (hProd : ∀ {R S : Type u} [CommRing R] [CommRing S], P R → P S → P (R × S))
    (hSubsing : ∀ {R : Type u} [CommRing R] [Subsingleton R], P R)
    (hField : ∀ {K : Type u} [Field K], (2 : K) = 0 →
      ∀ {C : Type u} [AddCommGroup C] [Fintype C] [IsAddCyclic C] (e : ℕ),
        (∀ g : C, (2 ^ e) • g = 0) → P (AddMonoidAlgebra K C))
    {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) :
    P (AddMonoidAlgebra F2 G) := by
  classical
  obtain ⟨e, G2, Godd, ⟨eqG⟩, hexp, hodd⟩ := exists_twoPart_oddPart_equiv G
  rw [Nat.card_eq_fintype_card] at hodd
  have h2_G2 : Fintype.card {x : G2 // x + x = 0} ≤ 2 := by
    let inj : {x : G2 // x + x = 0} → {g : G // g + g = 0} :=
      fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
    have hinj : Function.Injective inj := fun x y h => by
      have h' : x.val.val = y.val.val := congrArg (fun t : {g : G // g + g = 0} => t.val) h
      exact Subtype.ext (Subtype.ext h')
    exact (Fintype.card_le_of_injective inj hinj).trans h2
  have : IsAddCyclic G2 := isAddCyclic_of_twoPower_of_twoTorsion_le_two hexp h2_G2
  have hvn : ∀ a : AddMonoidAlgebra F2 Godd, IsVNRegular a :=
    exists_isVNRegular_addMonoidAlgebra_of_odd hodd
  have : Finite (AddMonoidAlgebra F2 Godd) := Finite.of_equiv (Godd → F2) toAlg.toEquiv
  have hP_prod : P (AddMonoidAlgebra (AddMonoidAlgebra F2 Godd) G2) :=
    prop_of_isArtinian_of_isVNRegular (fun R _ => P (AddMonoidAlgebra R G2))
      (fun e' => hEquiv (addMonoidAlgebraCoeffEquiv e'))
      (fun h1 h2' => hEquiv addMonoidAlgebraProdCoeffEquiv.symm (hProd h1 h2'))
      (@fun R _ _ => by
        have : Subsingleton (AddMonoidAlgebra R G2) :=
          ⟨fun x y => by ext m; exact Subsingleton.elim _ _⟩
        exact hSubsing)
      _ two_eq_zero_addMonoidAlgebra hvn (fun {K} _ h2K => hField h2K e hexp)
  let eDom : AddMonoidAlgebra F2 G ≃+* AddMonoidAlgebra F2 (G2 × Godd) :=
    (AddMonoidAlgebra.domCongr F2 F2 eqG).toRingEquiv
  let eFull : AddMonoidAlgebra F2 G ≃+* AddMonoidAlgebra (AddMonoidAlgebra F2 Godd) G2 :=
    eDom.trans addMonoidAlgebraProdGroupEquiv
  exact hEquiv eFull.symm hP_prod

/-- Sufficiency (`⇐`) of the 2-torsion PIR criterion: for every finite abelian group `G`
whose 2-torsion subgroup has size at most `2` (equivalently, cyclic Sylow 2-subgroup), the group
algebra `AddMonoidAlgebra F2 G` is a principal ideal ring. -/
theorem isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) :
    IsPrincipalIdealRing (AddMonoidAlgebra F2 G) :=
  prop_addMonoidAlgebra_of_twoTorsion_le_two
    (fun R _ => IsPrincipalIdealRing R)
    (fun e _ => IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective)
    (fun _ _ => isPrincipalIdealRing_prod)
    (fun {R} _ _ => ⟨fun I => ⟨⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩⟩)
    (fun {K} _ _ {C} _ _ _ _ _ => isPrincipalIdealRing_addMonoidAlgebra_of_field_of_isAddCyclic)
    h2

/-- Every finite cyclic additive group `G` has `Fintype.card {g : G // g + g = 0} ≤ 2`. -/
theorem twoTorsion_le_two_of_isAddCyclic {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [IsAddCyclic G] : Fintype.card {g : G // g + g = 0} ≤ 2 := by
  classical
  obtain ⟨g₀, hg₀⟩ := IsAddCyclic.exists_zsmul_surjective (G := G)
  let N : ℕ := Fintype.card G
  have hNpos : 0 < N := Fintype.card_pos
  have hord : addOrderOf g₀ = N := by
    apply le_antisymm
    · exact Nat.le_of_dvd hNpos addOrderOf_dvd_card
    · have hsurj : Function.Surjective (fun k : ZMod (addOrderOf g₀) => k.val • g₀) := by
        intro g
        obtain ⟨k, rfl⟩ := hg₀ g
        let d : ℕ := addOrderOf g₀
        have hd : 0 < d := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite g₀)
        have : NeZero d := ⟨hd.ne'⟩
        let r : ℤ := k % (d : ℤ)
        have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hd.ne')
        have hrlt : r.toNat < d := by
          have := Int.emod_lt_of_pos k (Nat.cast_pos.2 hd)
          omega
        refine ⟨(r.toNat : ZMod d), ?_⟩
        change (r.toNat : ZMod d).val • g₀ = k • g₀
        rw [ZMod.val_natCast_of_lt hrlt, ← natCast_zsmul, Int.toNat_of_nonneg hr0]
        have hmod : k = (d : ℤ) * (k / (d : ℤ)) + r := (Int.mul_ediv_add_emod k (d : ℤ)).symm
        calc
          r • g₀ = ((d : ℤ) * (k / (d : ℤ))) • g₀ + r • g₀ := by
            rw [mul_comm, mul_zsmul, natCast_zsmul, addOrderOf_nsmul_eq_zero, zsmul_zero, zero_add]
          _ = ((d : ℤ) * (k / (d : ℤ)) + r) • g₀ := (add_zsmul _ _ _).symm
          _ = k • g₀ := by rw [← hmod]
      have hd : 0 < addOrderOf g₀ := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite g₀)
      have : NeZero (addOrderOf g₀) := ⟨hd.ne'⟩
      simpa [N, ZMod.card] using Fintype.card_le_of_surjective _ hsurj
  have hmem : ∀ x : {g : G // g + g = 0},
      x.val = 0 ∨ x.val = (N / 2) • g₀ := fun ⟨g, hg⟩ => by
    obtain ⟨k, rfl⟩ := hg₀ g
    dsimp only at hg ⊢
    have h2k : (2 * k) • g₀ = 0 := by rw [mul_zsmul, two_zsmul]; exact hg
    have hdvd : (N : ℤ) ∣ 2 * k := by
      rw [← hord]; exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h2k
    let r : ℤ := k % (N : ℤ)
    have hrem_div : (N : ℤ) ∣ 2 * r := by
      have h1 : (N : ℤ) ∣ 2 * k - 2 * ((N : ℤ) * (k / (N : ℤ))) :=
        dvd_sub hdvd ⟨2 * (k / (N : ℤ)), by ring⟩
      have h2' : 2 * k - 2 * ((N : ℤ) * (k / (N : ℤ))) = 2 * r := by
        have := Int.mul_ediv_add_emod k (N : ℤ)
        linarith
      rwa [h2'] at h1
    have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hNpos.ne')
    have hrlt : r < (N : ℤ) := Int.emod_lt_of_pos k (Nat.cast_pos.2 hNpos)
    have hk_eq : k • g₀ = r • g₀ := by
      have hmod : k = (N : ℤ) * (k / (N : ℤ)) + r := (Int.mul_ediv_add_emod k (N : ℤ)).symm
      conv_lhs => rw [hmod]
      rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero,
        zsmul_zero, zero_add]
    obtain ⟨t, ht⟩ := hrem_div
    have ht0 : 0 ≤ t := by nlinarith
    have ht2 : t < 2 := by nlinarith
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · left
      have hrzero : r = 0 := by omega
      rw [hk_eq, hrzero, zero_zsmul]
    · right
      have hr_eq : r = (N / 2 : ℕ) := by omega
      rw [hk_eq, hr_eq, natCast_zsmul]
  have hsub : (Finset.univ : Finset {g : G // g + g = 0}).image Subtype.val ⊆
      ({0, (N / 2) • g₀} : Finset G) := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    rcases hmem x with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    Fintype.card {g : G // g + g = 0}
        = ((Finset.univ : Finset {g : G // g + g = 0}).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ({0, (N / 2) • g₀} : Finset G).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- `AddMonoidAlgebra F2 G` is a principal ideal ring for every finite cyclic group `G`. -/
theorem isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic {G : Type*} [AddCommGroup G]
    [Finite G] [IsAddCyclic G] : IsPrincipalIdealRing (AddMonoidAlgebra F2 G) := by
  classical
  have := Fintype.ofFinite G
  exact isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two twoTorsion_le_two_of_isAddCyclic

/-- `AddMonoidAlgebra F2 (ZMod n)` is a principal ideal ring for every `n ≥ 1` (even or odd). -/
theorem isPrincipalIdealRing_addMonoidAlgebra_zmod (n : ℕ) [NeZero n] :
    IsPrincipalIdealRing (AddMonoidAlgebra F2 (ZMod n)) :=
  isPrincipalIdealRing_addMonoidAlgebra_of_isAddCyclic

/-! ### Part 4: Corollaries for cyclic-Sylow-2 and cyclic abelian tricycle codes -/

section UnconditionalCorollaries

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every finite abelian group with cyclic
Sylow 2-subgroup (`Fintype.card {g : G // g + g = 0} ≤ 2`, including all cyclic groups `ZMod n`
and all odd-order abelian groups) — arXiv:2508.10714v2. -/
theorem zDistance_le_xDistance_of_twoTorsion_le_two (h2 : Fintype.card {g : G // g + g = 0} ≤ 2)
    (a b c : G → F2) : (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact zDistance_le_xDistance_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for every finite cyclic group `G`
(even or odd order). -/
theorem zDistance_le_xDistance_of_isAddCyclic [IsAddCyclic G] (a b c : G → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_twoTorsion_le_two twoTorsion_le_two_of_isAddCyclic a b c

/-- Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`) for `ZMod n`, for every `n ≥ 1`
(even or odd). -/
theorem zDistance_le_xDistance_zmod (n : ℕ) [NeZero n] (a b c : ZMod n → F2) :
    (groupCode a b c).zDistance ≤ (groupCode a b c).xDistance :=
  zDistance_le_xDistance_of_isAddCyclic a b c

/-- Overall distance `d = d_Z` for every finite abelian group with `|G[2]| ≤ 2`. -/
theorem distance_toStabCode_eq_zDistance_of_twoTorsion_le_two
    (h2 : Fintype.card {g : G // g + g = 0} ≤ 2) (a b c : G → F2) :
    (groupCode a b c).toStabCode.distance = (groupCode a b c).zDistance := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact distance_toStabCode_eq_zDistance_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- Logical dimension `k = 3 · dim(ker A ∩ ker B ∩ ker C)` for every finite abelian group
with `|G[2]| ≤ 2` (including all cyclic groups `ZMod n`, even or odd). -/
theorem numLogical_groupCode_of_twoTorsion_le_two (h2 : Fintype.card {g : G // g + g = 0} ≤ 2)
    (a b c : G → F2) :
    (groupCode a b c).toStabCode.numLogical = 3 * Module.finrank F2 (commonKer a b c) := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact numLogical_groupCode_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

/-- Metacheck homology dimension `dim(ker H_meta) = dim(im H_Z) + k` for every finite
abelian group with `|G[2]| ≤ 2`. -/
theorem finrank_ker_hMeta_of_twoTorsion_le_two (h2 : Fintype.card {g : G // g + g = 0} ≤ 2)
    (a b c : G → F2) :
    Module.finrank F2
        (LinearMap.ker (hMeta (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) =
      Module.finrank F2
          (LinearMap.range (hZ (circMatrix a) (circMatrix b) (circMatrix c)).mulVecLin) +
        (groupCode a b c).toStabCode.numLogical := by
  have := isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two h2
  exact finrank_ker_hMeta_of_isPrincipalTriple
    (isPrincipalTriple_of_isPrincipalIdealRing _ _ _)

end UnconditionalCorollaries

end RingStructure

end Tricycle
