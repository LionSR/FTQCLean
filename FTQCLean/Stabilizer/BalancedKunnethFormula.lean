/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BalancedKunnethInvariant
import FTQCLean.Stabilizer.KunnethHomology
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants

/-!
# The balanced Künneth formula for groups of odd order

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.6, L1081–1082, after arXiv:2012.09271) state,
for a finite group `G` of odd order acting on complexes `C` and `D` over `𝔽₂`,
`H_n(C ⊗_G D) ≅ ⊕_{p+q=n} H_p(C) ⊗_G H_q(D)`. Here `M ⊗_G N` is the tensor product over the
group algebra `𝔽₂[G]`, with `C` a right and `D` a left module; with the right action written as
`m g = g⁻¹ m`, it is the space of coinvariants `(M ⊗ N)_G` of the diagonal action, Mathlib's
`Representation.Coinvariants (ρ.tprod σ)`.

The proof has two steps.

1. `Stabilizer/BalancedKunnethInvariant.lean`: `b_n(C ⊗_G D) = dim H_n(C ⊗ D)^G` for `|G|` odd.
2. Here: the Künneth isomorphism `BasedComplex.kunnethEquiv` is `G`-equivariant
   (`IsAction.kunnethMap_tprod`), so `H_n(C ⊗ D)^G ≅ ⊕ (H_p(C) ⊗ H_q(D))^G`; and for `|G|`
   odd the invariants and coinvariants of a representation over `𝔽₂` have the same dimension
   (`Representation.finrank_coinvariants_eq_finrank_invariants`, by averaging over `G`).

No freeness of the actions is needed.

## Main definitions

* `IsAction.chainRep`: the representation of `G` on the `k`-chains, `x ↦ x ∘ g⁻¹`.
* `IsAction.homologyRep`: the induced representation on `H_k(C)`.

## Main statements

* `IsAction.kunnethMap_tprod`: the Künneth isomorphism is equivariant.
* `IsAction.finrank_invariants_homologyRep_add`:
  `dim H_k(C)^G + dim B_k = dim W_k`, with `W_k` the cycles with invariant class.
* `Representation.finrank_coinvariants_eq_finrank_invariants`: `dim V_G = dim V^G` for `|G|`
  odd over `𝔽₂`.
* `IsAction.betti_balancedProduct_eq_sum`: **the balanced Künneth formula**, dimension form,
  `b_n(C ⊗_G D) = Σ_{p+q=n} dim (H_p(C) ⊗_G H_q(D))`.
* `IsAction.numLogical_balancedProductCSS`: the number of logical qubits of a balanced
  product code.
* `IsAction.nonempty_homology_balancedProduct_equiv`: `H_n(C ⊗_G D) ≅ ⊕ H_p(C) ⊗_G H_q(D)`
  as vector spaces.
-/

open Finset Matrix Module TensorProduct

/-- The additive group of a homology space, named so that instance search finds it for every
member of a family `fun m => C.Homology (f m)` (products over antidiagonals below). -/
instance BasedComplex.instAddCommGroupHomology (C : BasedComplex) (k : ℕ) :
    AddCommGroup (C.Homology k) := inferInstance

/-- The `𝔽₂`-module structure of a homology space, named for the same reason. -/
instance BasedComplex.instModuleHomology (C : BasedComplex) (k : ℕ) :
    Module F2 (C.Homology k) := inferInstance

/-! ### Invariants and coinvariants for groups of odd order over `𝔽₂` -/

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module F2 V]

/-- Every vector of an `𝔽₂`-space is its own negative: `v + v = 0` (used for the balanced Künneth
formula, Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem f2_add_self (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

/-- An odd multiple of a vector of an `𝔽₂`-space is the vector (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082: `|G|` odd). -/
theorem odd_nsmul_eq_self {m : ℕ} (hm : Odd m) (v : V) : m • v = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [add_nsmul, one_nsmul, mul_comm, mul_nsmul, two_nsmul, f2_add_self, zero_add]

variable [Fintype G] (ρ : Representation F2 G V)

/-- The sum `Σ_g ρ(g)` over the group. -/
def groupSum : V →ₗ[F2] V := ∑ g : G, ρ g

/-- `(Σ_g ρ(g)) v = Σ_g ρ(g) v` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem groupSum_apply (v : V) : ρ.groupSum v = ∑ g : G, ρ g v := by
  simp only [groupSum, LinearMap.coe_sum, Finset.sum_apply]

/-- The sum over the group lands in the invariants (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1081–1082). -/
theorem groupSum_mem_invariants (v : V) : ρ.groupSum v ∈ ρ.invariants := fun h => by
  rw [groupSum_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => by
    rw [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp]

/-- For `|G|` odd the sum over the group fixes the invariants (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem groupSum_of_mem_invariants (hG : Odd (Fintype.card G)) {v : V}
    (hv : v ∈ ρ.invariants) : ρ.groupSum v = v := by
  rw [groupSum_apply, Finset.sum_congr rfl fun g _ => hv g, Finset.sum_const, Finset.card_univ,
    odd_nsmul_eq_self hG]

/-- The sum over the group kills the relations `ρ(g) x − x` of the coinvariants
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem groupSum_sub (g : G) (x : V) : ρ.groupSum (ρ g x - x) = 0 := by
  rw [map_sub, groupSum_apply, groupSum_apply, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by
    rw [Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]

/-- The sum over the group factors through the coinvariants (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem coinvariantsKer_le_ker_groupSum : Coinvariants.ker ρ ≤ LinearMap.ker ρ.groupSum :=
  Submodule.span_le.2 <| by
    rintro _ ⟨⟨g, x⟩, rfl⟩
    exact ρ.groupSum_sub g x

/-- **Invariants and coinvariants have the same dimension for a group of odd order over `𝔽₂`**:
the composite `V^G → V → V_G` is bijective, since the sum over the group is the identity on
`V^G`, kills the relations `ρ(g) x − x`, and differs from the identity by a sum of relations
(`|G| ≡ 1 mod 2`). Used in the balanced Künneth formula, Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082. -/
theorem finrank_coinvariants_eq_finrank_invariants (hG : Odd (Fintype.card G)) :
    finrank F2 ρ.Coinvariants = finrank F2 ρ.invariants := by
  set π : ρ.invariants →ₗ[F2] ρ.Coinvariants := Coinvariants.mk ρ ∘ₗ ρ.invariants.subtype
  have hinj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun v hv => ?_
    have h0 : ρ.groupSum v = 0 :=
      ρ.coinvariantsKer_le_ker_groupSum ((Coinvariants.mk_eq_zero ρ).1 hv)
    rw [ρ.groupSum_of_mem_invariants hG v.property] at h0
    exact Subtype.ext h0
  have hsurj : Function.Surjective π := by
    intro c
    induction c using Coinvariants.induction_on with | h x => ?_
    refine ⟨⟨ρ.groupSum x, ρ.groupSum_mem_invariants x⟩, ?_⟩
    change Coinvariants.mk ρ (ρ.groupSum x) = Coinvariants.mk ρ x
    rw [Coinvariants.mk_eq_iff]
    have : ρ.groupSum x - x = ∑ g : G, (ρ g x - x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, odd_nsmul_eq_self hG,
        groupSum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun g _ => Coinvariants.sub_mem_ker g x
  exact (LinearEquiv.ofBijective π ⟨hinj, hsurj⟩).finrank_eq.symm

end Representation

/-- Invariants under an equivariant isomorphism from a finite product: if
`Φ : Π i, V_i ≅ W` intertwines the product action with `τ`, then
`dim W^G = Σ_i dim V_i^G`. -/
theorem Representation.finrank_invariants_of_piEquiv {G ι W : Type*} [Group G] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F2 (V i)]
    [∀ i, FiniteDimensional F2 (V i)] [AddCommGroup W] [Module F2 W]
    (ρ : ∀ i, Representation F2 G (V i)) (τ : Representation F2 G W)
    (Φ : (Π i, V i) ≃ₗ[F2] W) (hΦ : ∀ g t, Φ (fun i => ρ i g (t i)) = τ g (Φ t)) :
    finrank F2 τ.invariants = ∑ i, finrank F2 (ρ i).invariants := by
  set ψ : (Π i, (ρ i).invariants) →ₗ[F2] W :=
    Φ.toLinearMap ∘ₗ LinearMap.piMap fun i => (ρ i).invariants.subtype
  have hinj : Function.Injective ψ := fun s t hst => by
    have := Φ.injective hst
    funext i
    exact Subtype.ext (congrFun this i)
  have hrange : LinearMap.range ψ = τ.invariants := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩ g
      change τ g (Φ fun i => (t i : V i)) = Φ fun i => (t i : V i)
      rw [← hΦ]
      congr 1
      funext i
      exact (t i).property g
    · intro hw
      refine ⟨fun i => ⟨Φ.symm w i, fun g => ?_⟩, ?_⟩
      · have h := (hΦ g (Φ.symm w)).trans (by rw [LinearEquiv.apply_symm_apply, hw g])
        exact congrFun (Φ.injective (h.trans (Φ.apply_symm_apply w).symm)) i
      · change Φ (fun i => Φ.symm w i) = w
        exact LinearEquiv.apply_symm_apply Φ w
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]

/-- For a surjective linear map `f`, `dim f⁻¹(S) = dim S + dim ker f`. -/
theorem Submodule.finrank_comap_of_surjective {M N : Type*} [AddCommGroup M] [Module F2 M]
    [FiniteDimensional F2 M] [AddCommGroup N] [Module F2 N] {f : M →ₗ[F2] N}
    (hf : Function.Surjective f) (S : Submodule F2 N) :
    finrank F2 (S.comap f) = finrank F2 S + finrank F2 (LinearMap.ker f) := by
  have : FiniteDimensional F2 N := Module.Finite.of_surjective f hf
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker (S.mkQ ∘ₗ f)
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at h1
  rw [LinearMap.range_eq_top.2 (by
      rw [LinearMap.coe_comp]; exact (Submodule.mkQ_surjective S).comp hf), finrank_top,
    LinearMap.ker_comp, Submodule.ker_mkQ] at h2
  have h3 := S.finrank_quotient_add_finrank
  omega

namespace BasedComplex.IsAction

variable {G : Type*} [Group G] {C : BasedComplex} {act : C.CellAction G} (A : C.IsAction act)

/-! ### The representations on chains and on homology -/

/-- **The representation of `G` on the `k`-chains** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1076–1078): `g · x = x ∘ g⁻¹`. -/
def chainRep (_ : C.IsAction act) (k : ℕ) : Representation F2 G (C.Cell k → F2) where
  toFun g := LinearMap.funLeft F2 F2 (act k g⁻¹)
  map_one' := LinearMap.ext fun x => funext fun a => by
    simp only [LinearMap.funLeft_apply, inv_one, map_one, Equiv.Perm.coe_one, id_eq,
      one_apply_eq_self]
  map_mul' g h := LinearMap.ext fun x => funext fun a => by
    simp only [LinearMap.funLeft_apply, mul_apply_eq_comp, _root_.mul_inv_rev,
      act_mul_apply]

/-- `g · x = x ∘ g⁻¹` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1076–1078). -/
theorem chainRep_apply (k : ℕ) (g : G) (x : C.Cell k → F2) :
    A.chainRep k g x = x ∘ act k g⁻¹ :=
  rfl

/-- **The representation of `G` on the homology** `H_k(C)` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082), induced by `chainRep`. -/
def homologyRep (k : ℕ) : Representation F2 G (C.Homology k) where
  toFun g := (C.boundariesIn k).mapQ (C.boundariesIn k)
    ((A.chainRep k g).restrict fun _ hx => A.comp_act_mem_cycles g⁻¹ hx)
    fun _ hz => A.comp_act_mem_boundaries g⁻¹ hz
  map_one' := Submodule.linearMap_qext _ <| LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, map_one,
      one_apply_eq_self]
    rfl
  map_mul' g h := Submodule.linearMap_qext _ <| LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, map_mul,
      mul_apply_eq_comp]
    rfl

/-- `g · [z] = [z ∘ g⁻¹]` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem homologyRep_mk (k : ℕ) (g : G) (z : C.cycles k) :
    A.homologyRep k g (C.homologyMk k z) =
      C.homologyMk k ⟨(z : C.Cell k → F2) ∘ act k g⁻¹, A.comp_act_mem_cycles g⁻¹ z.property⟩ :=
  rfl

/-- The invariant homology classes are the classes of the cycles with invariant class: the
preimage of `H_k(C)^G` in the cycles is `W_k` (`IsAction.invariantClasses`). -/
theorem mem_invariants_homologyRep_iff {k : ℕ} (z : C.cycles k) :
    C.homologyMk k z ∈ (A.homologyRep k).invariants ↔
      (z : C.Cell k → F2) ∈ A.invariantClasses k := by
  have hsub : ∀ g : G, (z : C.Cell k → F2) ∘ act k g - z = (z : C.Cell k → F2) ∘ act k g + z :=
    fun g => by
      funext a
      simp only [Pi.sub_apply, Pi.add_apply, CharTwo.sub_eq_add]
  have key : ∀ g : G, A.homologyRep k g (C.homologyMk k z) = C.homologyMk k z ↔
      (z : C.Cell k → F2) ∘ act k g⁻¹ + z ∈ C.boundaries k := fun g => by
    rw [homologyRep_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      ← hsub]
    rfl
  rw [Representation.mem_invariants, mem_invariantClasses]
  simp only [key]
  constructor
  · intro h
    refine ⟨z.property, fun g => ?_⟩
    have := h g⁻¹
    rwa [inv_inv] at this
  · rintro ⟨-, h⟩ g
    exact h g⁻¹

/-- **`dim H_k(C)^G + dim B_k = dim W_k`**, with `W_k` the cycles whose class is invariant
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem finrank_invariants_homologyRep_add (k : ℕ) :
    finrank F2 (A.homologyRep k).invariants + finrank F2 (C.boundaries k) =
      finrank F2 (A.invariantClasses k) := by
  have hW : ((A.homologyRep k).invariants.comap (C.homologyMk k)).map (C.cycles k).subtype =
      A.invariantClasses k := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (A.mem_invariants_homologyRep_iff z).1 hz
    · intro hx
      exact ⟨⟨x, ((A.mem_invariantClasses).1 hx).1⟩,
        (A.mem_invariants_homologyRep_iff ⟨x, _⟩).2 hx, rfl⟩
  have h1 := Submodule.finrank_comap_of_surjective (Submodule.mkQ_surjective (C.boundariesIn k))
    (A.homologyRep k).invariants
  rw [Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (C.boundaries_le_cycles k)).finrank_eq] at h1
  rw [← hW, Submodule.finrank_map_subtype_eq, ← h1]

/-! ### Equivariance of the Künneth isomorphism -/

section Tensor

variable {D : BasedComplex} {actD : D.CellAction G} (B : D.IsAction actD)

/-- **The cross product is equivariant** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6,
L1076): `(x ∘ g) × (y ∘ g) = (x × y) ∘ g` for the diagonal action. -/
theorem cross_comp_act {n p q : ℕ} (h : p + q = n) (g : G) (x : C.Cell p → F2)
    (y : D.Cell q → F2) :
    BasedComplex.cross p q h (x ∘ act p g) (y ∘ actD q g) =
      BasedComplex.cross p q h x y ∘ tensorAct act actD n g := by
  refine BasedComplex.tensor_funext fun m u v => ?_
  by_cases hm : m = BasedComplex.blk p q h
  · subst hm
    exact (BasedComplex.cross_apply_mk h _ _ u v).trans
      (BasedComplex.cross_apply_mk h x y _ _).symm
  · rw [BasedComplex.cross_apply_of_ne h _ _ hm]
    exact (BasedComplex.cross_apply_of_ne h x y hm _ _).symm

/-- **The cross product on homology is equivariant** for the diagonal action (Breuckmann–
Eberhardt, arXiv:2103.06309v2, App. A.6, L1076–1082). -/
theorem crossHom_tprod {n p q : ℕ} (h : p + q = n) (g : G)
    (t : C.Homology p ⊗[F2] D.Homology q) :
    BasedComplex.crossHom p q h ((A.homologyRep p).tprod (B.homologyRep q) g t) =
      (A.tensor B).homologyRep n g (BasedComplex.crossHom p q h t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    induction x using Submodule.Quotient.induction_on with | _ z => ?_
    induction y using Submodule.Quotient.induction_on with | _ w => ?_
    rw [Representation.tprod_apply, TensorProduct.map_tmul, BasedComplex.crossHom_tmul,
      BasedComplex.crossHom_tmul]
    change BasedComplex.crossBilin p q h (A.homologyRep p g (C.homologyMk p z))
      (B.homologyRep q g (D.homologyMk q w)) =
        (A.tensor B).homologyRep n g
          (BasedComplex.crossBilin p q h (C.homologyMk p z) (D.homologyMk q w))
    rw [homologyRep_mk, homologyRep_mk, BasedComplex.crossBilin_mk, BasedComplex.crossBilin_mk,
      homologyRep_mk]
    congr 2
    exact cross_comp_act h g⁻¹ z.val w.val
  | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]

/-- **The Künneth isomorphism is equivariant** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1081–1082): it intertwines the diagonal actions on `⊕ H_p(C) ⊗ H_q(D)` and on
`H_n(C ⊗ D)`. -/
theorem kunnethMap_tprod (n : ℕ) (g : G)
    (t : Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) :
    BasedComplex.kunnethMap C D n
        (fun m => (A.homologyRep m.val.1).tprod (B.homologyRep m.val.2) g (t m)) =
      (A.tensor B).homologyRep n g (BasedComplex.kunnethMap C D n t) := by
  rw [BasedComplex.kunnethMap_apply, BasedComplex.kunnethMap_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => A.crossHom_tprod B m.add_eq g (t m)

/-- **The invariant homology of `C ⊗ D`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6,
L1081–1082): `dim H_n(C ⊗ D)^G = Σ_{p+q=n} dim (H_p(C) ⊗ H_q(D))^G`. -/
theorem finrank_invariants_homologyRep_tensor (n : ℕ) :
    finrank F2 ((A.tensor B).homologyRep n).invariants =
      ∑ p ∈ antidiagonal n,
        finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).invariants := by
  rw [Representation.finrank_invariants_of_piEquiv
    (fun m : Antidiag n => (A.homologyRep m.val.1).tprod (B.homologyRep m.val.2))
    ((A.tensor B).homologyRep n) (BasedComplex.kunnethEquiv C D n) (A.kunnethMap_tprod B n)]
  exact Finset.sum_coe_sort (antidiagonal n)
    (fun p => finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).invariants)

/-! ### The balanced Künneth formula -/

variable [Fintype G]

/-- **The balanced Künneth formula, dimension form** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1081–1082; arXiv:2012.09271): for a finite group `G` of odd order acting on based
complexes `C` and `D`,
`b_n(C ⊗_G D) = Σ_{p+q=n} dim (H_p(C) ⊗_{𝔽₂[G]} H_q(D))`, where `H_p(C) ⊗_{𝔽₂[G]} H_q(D)` is
the space of coinvariants of the diagonal action on `H_p(C) ⊗ H_q(D)`. -/
theorem betti_balancedProduct_eq_sum (hG : Odd (Fintype.card G)) (n : ℕ) :
    (A.balancedProduct B).betti n =
      ∑ p ∈ antidiagonal n,
        finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).Coinvariants := by
  rw [A.betti_balancedProduct_eq_invariant B hG n]
  have h1 := (A.tensor B).finrank_invariants_homologyRep_add n
  rw [A.finrank_invariants_homologyRep_tensor B n] at h1
  have h2 : ∀ p ∈ antidiagonal n,
      finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).Coinvariants =
        finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).invariants := fun p _ =>
    Representation.finrank_coinvariants_eq_finrank_invariants _ hG
  rw [Finset.sum_congr rfl h2]
  omega

/-- **Logical qubits of a balanced product code** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§4.4, L575–576, and App. A.6, L1081–1082): for `|G|` odd, the CSS code of `C ⊗_G D` at degree
`i + 1` encodes `Σ_{p+q=i+1} dim (H_p(C) ⊗_{𝔽₂[G]} H_q(D))` logical qubits. -/
theorem numLogical_balancedProductCSS (hG : Odd (Fintype.card G)) (i : ℕ) :
    (A.balancedProductCSS B i).toStabCode.numLogical =
      ∑ p ∈ antidiagonal (i + 1),
        finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).Coinvariants := by
  rw [balancedProductCSS, BasedComplex.numLogical_css_eq_betti, A.betti_balancedProduct_eq_sum B hG]

/-- **The balanced Künneth formula** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6,
L1081–1082): for `|G|` odd, `H_n(C ⊗_G D) ≅ ⊕_{p+q=n} H_p(C) ⊗_{𝔽₂[G]} H_q(D)` as vector
spaces over `𝔽₂`. The isomorphism is obtained from the dimension count; the natural
identification goes through `H_n(C ⊗ D)^G` and the equivariant Künneth isomorphism
`BasedComplex.kunnethEquiv` (`IsAction.kunnethMap_tprod`). -/
theorem nonempty_homology_balancedProduct_equiv (hG : Odd (Fintype.card G)) (n : ℕ) :
    Nonempty ((A.balancedProduct B).Homology n ≃ₗ[F2]
      Π m : Antidiag n,
        ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).Coinvariants) := by
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  have hpi := Module.finrank_pi_fintype (R := F2)
    (M := fun m : Antidiag n =>
      ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).Coinvariants)
  rw [hpi, BasedComplex.finrank_homology, A.betti_balancedProduct_eq_sum B hG]
  exact (Finset.sum_coe_sort (antidiagonal n)
    (fun p => finrank F2 ((A.homologyRep p.1).tprod (B.homologyRep p.2)).Coinvariants)).symm

end Tensor

end BasedComplex.IsAction
