/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.KunnethFormula

/-!
# The balanced Künneth isomorphism as a natural linear equivalence

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.6, L1081–1082, after arXiv:2012.09271): for a
finite group `G` of odd order acting on complexes `C` and `D` over `𝔽₂`,
`H_n(C ⊗_G D) ≅ ⊕_{p+q=n} H_p(C) ⊗_G H_q(D)`.
`Stabilizer/ProductCodes/BalancedProduct/KunnethFormula.lean` proves the dimension count and states
the isomorphism as existence. This file gives the natural map on the invariant homology
`H_n(C ⊗ D)^G` (whose dimension is `b_n(C ⊗_G D)`, `IsAction.betti_balancedProduct_eq_invariant`) as
one linear equivalence:

`H_n(C ⊗ D)^G ≃ ⊕_{p+q=n} (H_p(C) ⊗ H_q(D))^G ≃ ⊕_{p+q=n} (H_p(C) ⊗ H_q(D))_G`,

the inverse of the Künneth isomorphism `BasedComplex.kunnethEquiv` restricted to the invariants
(it is equivariant, `IsAction.kunnethMap_tprod`), followed in each block by the projection
of the invariants onto the coinvariants, which is bijective for `|G|` odd.

## Main definitions

* `Representation.invariantsToCoinvariants`, `Representation.invariantsEquivCoinvariants`: the
  composite `V^G → V → V_G`, and the equivalence it gives for `|G|` odd over `𝔽₂`.
* `Representation.invariantsPiEquiv`: an equivariant equivalence from a finite product restricts
  to the invariants.
* `IsAction.invariantsKunnethEquiv`: `⊕ (H_p(C) ⊗ H_q(D))^G ≃ H_n(C ⊗ D)^G`.
* `IsAction.balancedKunnethEquiv`: `H_n(C ⊗ D)^G ≃ ⊕ H_p(C) ⊗_G H_q(D)`.

## Main statements

* `IsAction.balancedKunnethEquiv_invariantsKunnethEquiv`: the equivalence sends the class
  `Σ [z_p × w_q]` of invariant Künneth data to the coinvariant classes of its components.
* `IsAction.finrank_balancedProduct_homology_eq`: `dim H_n(C ⊗_G D) = dim H_n(C ⊗ D)^G`,
  so the target of `balancedKunnethEquiv` has dimension `b_n(C ⊗_G D)`.
-/

open Finset Module TensorProduct

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module F2 V] (ρ : Representation F2 G V)

/-- **The natural map `V^G → V_G`**, the inclusion of the invariants followed by the projection
onto the coinvariants (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
noncomputable def invariantsToCoinvariants : ρ.invariants →ₗ[F2] ρ.Coinvariants :=
  Coinvariants.mk ρ ∘ₗ ρ.invariants.subtype

/-- The natural map sends an invariant vector to its coinvariant class. -/
@[simp] theorem invariantsToCoinvariants_apply (v : ρ.invariants) :
    ρ.invariantsToCoinvariants v = Coinvariants.mk ρ (v : V) :=
  rfl

variable [Fintype G]

/-- **For `|G|` odd the natural map `V^G → V_G` is bijective over `𝔽₂`** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082): the sum over the group is the identity on `V^G`,
kills the relations `ρ(g) x − x`, and differs from the identity by a sum of relations. -/
theorem invariantsToCoinvariants_bijective (hG : Odd (Fintype.card G)) :
    Function.Bijective ρ.invariantsToCoinvariants := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun c => ?_⟩
  · have h0 : ρ.groupSum v = 0 :=
      ρ.coinvariantsKer_le_ker_groupSum ((Coinvariants.mk_eq_zero ρ).1 hv)
    rw [ρ.groupSum_of_mem_invariants hG v.property] at h0
    exact Subtype.ext h0
  · induction c using Coinvariants.induction_on with | h x => ?_
    refine ⟨⟨ρ.groupSum x, ρ.groupSum_mem_invariants x⟩, ?_⟩
    change Coinvariants.mk ρ (ρ.groupSum x) = Coinvariants.mk ρ x
    rw [Coinvariants.mk_eq_iff]
    have : ρ.groupSum x - x = ∑ g : G, (ρ g x - x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, odd_nsmul_eq_self hG,
        groupSum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun g _ => Coinvariants.sub_mem_ker g x

/-- **Invariants and coinvariants are naturally isomorphic for `|G|` odd over `𝔽₂`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
noncomputable def invariantsEquivCoinvariants (hG : Odd (Fintype.card G)) :
    ρ.invariants ≃ₗ[F2] ρ.Coinvariants :=
  LinearEquiv.ofBijective _ (ρ.invariantsToCoinvariants_bijective hG)

/-- The equivalence `V^G ≃ V_G` is the projection onto the coinvariants. -/
@[simp] theorem invariantsEquivCoinvariants_apply (hG : Odd (Fintype.card G))
    (v : ρ.invariants) : ρ.invariantsEquivCoinvariants hG v = Coinvariants.mk ρ (v : V) :=
  rfl

end Representation

/-- **An equivariant equivalence from a finite product restricts to the invariants**: if
`Φ : Π i, V_i ≃ W` intertwines the product action with `τ`, then `Φ` maps `Π i, V_i^G` onto
`W^G` (used for the Künneth isomorphism in the balanced Künneth formula, Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082). -/
noncomputable def Representation.invariantsPiEquiv {G ι W : Type*} [Group G] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F2 (V i)] [AddCommGroup W] [Module F2 W]
    (ρ : ∀ i, Representation F2 G (V i)) (τ : Representation F2 G W)
    (Φ : (Π i, V i) ≃ₗ[F2] W) (hΦ : ∀ g t, Φ (fun i => ρ i g (t i)) = τ g (Φ t)) :
    (Π i, (ρ i).invariants) ≃ₗ[F2] τ.invariants where
  toFun t := ⟨Φ fun i => (t i : V i), fun g => by
    rw [← hΦ]
    congr 1
    funext i
    exact (t i).property g⟩
  map_add' s t := Subtype.ext <| by
    change Φ (fun i => (s i : V i) + (t i : V i)) = Φ (fun i => (s i : V i)) + Φ fun i => t i
    rw [← map_add]
    rfl
  map_smul' c t := Subtype.ext <| by
    change Φ (fun i => c • (t i : V i)) = c • Φ (fun i => (t i : V i))
    rw [← map_smul]
    rfl
  invFun w := fun i => ⟨Φ.symm w i, fun g => by
    have h := (hΦ g (Φ.symm w)).trans (by rw [LinearEquiv.apply_symm_apply, w.property g])
    exact congrFun (Φ.injective (h.trans (Φ.apply_symm_apply w).symm)) i⟩
  left_inv t := funext fun i => Subtype.ext <| by
    change Φ.symm (Φ fun i => (t i : V i)) i = t i
    rw [LinearEquiv.symm_apply_apply]
  right_inv w := Subtype.ext <| by
    change Φ (fun i => Φ.symm w i) = w
    exact Φ.apply_symm_apply w

/-- The restriction of `Φ` to the invariants is `Φ`. -/
@[simp] theorem Representation.coe_invariantsPiEquiv_apply {G ι W : Type*} [Group G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module F2 (V i)] [AddCommGroup W]
    [Module F2 W] (ρ : ∀ i, Representation F2 G (V i)) (τ : Representation F2 G W)
    (Φ : (Π i, V i) ≃ₗ[F2] W) (hΦ : ∀ g t, Φ (fun i => ρ i g (t i)) = τ g (Φ t))
    (t : Π i, (ρ i).invariants) :
    (Representation.invariantsPiEquiv ρ τ Φ hΦ t : W) = Φ fun i => (t i : V i) :=
  rfl

namespace BasedComplex.IsAction

variable {G : Type*} [Group G] {C D : BasedComplex} {act : C.CellAction G} (A : C.IsAction act)
  {actD : D.CellAction G} (B : D.IsAction actD)

/-- **The Künneth isomorphism on invariants** `⊕_{p+q=n} (H_p(C) ⊗ H_q(D))^G ≃ H_n(C ⊗ D)^G`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3, L1002–1004 and App. A.6, L1081–1082): the
restriction of the equivariant isomorphism `BasedComplex.kunnethEquiv`. -/
noncomputable def invariantsKunnethEquiv (n : ℕ) :
    (Π m : Antidiag n, ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).invariants) ≃ₗ[F2]
      ((A.tensor B).homologyRep n).invariants :=
  Representation.invariantsPiEquiv
    (fun m : Antidiag n => (A.homologyRep m.val.1).tprod (B.homologyRep m.val.2))
    ((A.tensor B).homologyRep n) (BasedComplex.kunnethEquiv C D n) (A.kunnethMap_tprod B n)

/-- The Künneth isomorphism on invariants is the Künneth map. -/
@[simp] theorem coe_invariantsKunnethEquiv_apply (n : ℕ)
    (t : Π m : Antidiag n, ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).invariants) :
    (A.invariantsKunnethEquiv B n t : (C.tensor D).Homology n) =
      BasedComplex.kunnethMap C D n fun m => (t m : C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) :=
  rfl

variable [Fintype G]

/-- **The balanced Künneth isomorphism** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6,
L1081–1082; arXiv:2012.09271), for `|G|` odd, as one natural linear equivalence
`H_n(C ⊗ D)^G ≃ ⊕_{p+q=n} H_p(C) ⊗_{𝔽₂[G]} H_q(D)`: the inverse Künneth isomorphism on
invariants, then in each block the bijection `(H_p(C) ⊗ H_q(D))^G ≃ (H_p(C) ⊗ H_q(D))_G`. The
source has dimension `b_n(C ⊗_G D)` (`IsAction.finrank_balancedProduct_homology_eq`). -/
noncomputable def balancedKunnethEquiv (hG : Odd (Fintype.card G)) (n : ℕ) :
    ((A.tensor B).homologyRep n).invariants ≃ₗ[F2]
      Π m : Antidiag n, ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).Coinvariants :=
  (A.invariantsKunnethEquiv B n).symm ≪≫ₗ
    LinearEquiv.piCongrRight fun _ => Representation.invariantsEquivCoinvariants _ hG

/-- **Naturality of the balanced Künneth isomorphism** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1081–1082): the class `Σ_{p+q=n} [t_{p,q}]` given by invariant Künneth data `t` is sent
to the coinvariant classes of the components `t_{p,q}`. -/
@[simp] theorem balancedKunnethEquiv_invariantsKunnethEquiv (hG : Odd (Fintype.card G)) (n : ℕ)
    (t : Π m : Antidiag n, ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).invariants) :
    A.balancedKunnethEquiv B hG n (A.invariantsKunnethEquiv B n t) =
      fun m => Representation.Coinvariants.mk _
        (t m : C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) := by
  simp only [balancedKunnethEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- **The source of the balanced Künneth isomorphism has the dimension of `H_n(C ⊗_G D)`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082): for `|G|` odd,
`dim H_n(C ⊗_G D) = dim H_n(C ⊗ D)^G`. -/
theorem finrank_balancedProduct_homology_eq (hG : Odd (Fintype.card G)) (n : ℕ) :
    finrank F2 ((A.balancedProduct B).Homology n) =
      finrank F2 ((A.tensor B).homologyRep n).invariants := by
  rw [BasedComplex.finrank_homology, A.betti_balancedProduct_eq_invariant B hG]
  have h := (A.tensor B).finrank_invariants_homologyRep_add n
  omega

end BasedComplex.IsAction
