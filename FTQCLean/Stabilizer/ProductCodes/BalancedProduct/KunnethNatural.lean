/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.BalancedProduct.KunnethEquiv

/-!
# The natural isomorphism `H_n(C ⊗_G D) ≅ H_n(C ⊗ D)^G`

For a finite group `G` of odd order acting on a complex `E` over `𝔽₂`, the pullback of chains
along the orbit map `E_n → E_n / G` is a chain map onto the invariant chains
(`IsAction.d_mulVec_pullback`, `IsAction.range_pullback`). It induces a linear map
`H_n(E / G) → H_n(E)^G`, `[y] ↦ [y ∘ orbit]`, which this file shows to be an isomorphism. For
`E = C ⊗ D` with the diagonal action, `E / G = C ⊗_G D`, and composing with the balanced Künneth
equivalence `IsAction.balancedKunnethEquiv` gives one natural linear equivalence

`H_n(C ⊗_G D) ≃ ⊕_{p+q=n} H_p(C) ⊗_{𝔽₂[G]} H_q(D)`

(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082, after arXiv:2012.09271).

**Proof.** A class `[y]` goes to zero when `y ∘ orbit` is a boundary; it is also invariant, so it
lies in `B_n(E) ∩ E_n^G`, which is the pullback of the boundaries of `E / G`
(`IsAction.map_pullback_boundaries`); since the pullback is injective, `y` is a boundary.
The two spaces have the same dimension (`IsAction.betti_quotient_eq_invariant` and
`IsAction.finrank_invariants_homologyRep_add`), so the injective map is bijective.

## Main definitions

* `IsAction.quotientHomologyMap`: `H_n(E / G) → H_n(E)^G`, `[y] ↦ [y ∘ orbit]`.
* `IsAction.quotientHomologyEquiv`: the same map as a linear equivalence, for `|G|` odd.
* `IsAction.balancedProductHomologyEquiv`: `H_n(C ⊗_G D) ≃ H_n(C ⊗ D)^G`.
* `IsAction.balancedKunnethHomologyEquiv`: `H_n(C ⊗_G D) ≃ ⊕ H_p(C) ⊗_G H_q(D)`.

## Main statements

* `IsAction.quotientHomologyMap_injective`, `IsAction.finrank_quotient_homology_eq`.
* `IsAction.balancedKunnethHomologyEquiv_symm_apply`: the inverse of the balanced Künneth
  equivalence sends invariant Künneth data to the class whose pullback has Künneth components
  those data.
-/

open Finset Module TensorProduct

namespace BasedComplex.IsAction

variable {G : Type*} [Group G] [Fintype G] {C : BasedComplex} {act : C.CellAction G}
  (A : C.IsAction act)

/-- The pullback of a cycle of the quotient complex is a cycle (odd order; Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082). -/
theorem pullback_mem_cycles (hG : Odd (Fintype.card G)) {n : ℕ} {y : A.Orbit n → F2}
    (hy : y ∈ A.quotient.cycles n) : A.pullback n y ∈ C.cycles n := by
  have h : A.pullback n y ∈ (A.quotient.cycles n).map (A.pullback n) := ⟨y, hy, rfl⟩
  rw [A.map_pullback_cycles hG] at h
  exact h.1

/-- The pullback of a boundary of the quotient complex is a boundary (odd order). -/
theorem pullback_mem_boundaries (hG : Odd (Fintype.card G)) {n : ℕ} {y : A.Orbit n → F2}
    (hy : y ∈ A.quotient.boundaries n) : A.pullback n y ∈ C.boundaries n := by
  have h : A.pullback n y ∈ (A.quotient.boundaries n).map (A.pullback n) := ⟨y, hy, rfl⟩
  rw [A.map_pullback_boundaries hG] at h
  exact h.1

/-- The pullback on cycles, `Z_n(E / G) → Z_n(E)` (odd order). -/
noncomputable def pullbackCycles (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.quotient.cycles n →ₗ[F2] C.cycles n :=
  (A.pullback n ∘ₗ (A.quotient.cycles n).subtype).codRestrict (C.cycles n)
    fun y ↦ A.pullback_mem_cycles hG y.property

/-- **The pullback on homology** `H_n(E / G) → H_n(E)`, `[y] ↦ [y ∘ orbit]` (odd order;
Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082). -/
noncomputable def pullbackHomology (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.quotient.Homology n →ₗ[F2] C.Homology n :=
  (A.quotient.boundariesIn n).mapQ (C.boundariesIn n) (A.pullbackCycles hG n)
    fun _ hy ↦ A.pullback_mem_boundaries hG hy

/-- The pullback on homology sends the class of `y` to the class of `y ∘ orbit`. -/
theorem pullbackHomology_mk (hG : Odd (Fintype.card G)) (n : ℕ) (y : A.quotient.cycles n) :
    A.pullbackHomology hG n (A.quotient.homologyMk n y) =
      C.homologyMk n ⟨A.pullback n y.val, A.pullback_mem_cycles hG y.property⟩ :=
  rfl

/-- The pullback on homology lands in the invariant classes. -/
theorem pullbackHomology_mem_invariants (hG : Odd (Fintype.card G)) (n : ℕ)
    (c : A.quotient.Homology n) : A.pullbackHomology hG n c ∈ (A.homologyRep n).invariants := by
  induction c using Submodule.Quotient.induction_on with | H y => ?_
  change A.pullbackHomology hG n (A.quotient.homologyMk n y) ∈ _
  rw [pullbackHomology_mk, Representation.mem_invariants]
  intro g
  rw [homologyRep_mk]
  congr 2
  funext a
  exact A.pullback_mem_invariants n y.val g⁻¹ a

/-- **The natural map `H_n(E / G) → H_n(E)^G`** (odd order; Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082), `[y] ↦ [y ∘ orbit]`. -/
noncomputable def quotientHomologyMap (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.quotient.Homology n →ₗ[F2] (A.homologyRep n).invariants :=
  (A.pullbackHomology hG n).codRestrict _ (A.pullbackHomology_mem_invariants hG n)

/-- **The natural map is injective** (odd order): if `y ∘ orbit` is a boundary, it is an
invariant boundary, hence the pullback of a boundary of `E / G`, and `y` is that boundary. -/
theorem quotientHomologyMap_injective (hG : Odd (Fintype.card G)) (n : ℕ) :
    Function.Injective (A.quotientHomologyMap hG n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  induction c using Submodule.Quotient.induction_on with | H y => ?_
  have h0 : A.pullbackHomology hG n (A.quotient.homologyMk n y) = 0 :=
    congrArg Subtype.val hc
  rw [pullbackHomology_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  have hmem : A.pullback n y.val ∈ C.boundaries n ⊓ A.invariants n :=
    ⟨h0, A.pullback_mem_invariants n y.val⟩
  rw [← A.map_pullback_boundaries hG] at hmem
  obtain ⟨b, hb, hby⟩ := hmem
  have hyb : y.val = b := (A.pullback_injective n hby).symm
  change A.quotient.homologyMk n y = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change y.val ∈ A.quotient.boundaries n
  rw [hyb]
  exact hb

/-- **`dim H_n(E / G) = dim H_n(E)^G`** (odd order; Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1081–1082). -/
theorem finrank_quotient_homology_eq (hG : Odd (Fintype.card G)) (n : ℕ) :
    finrank F2 (A.quotient.Homology n) = finrank F2 (A.homologyRep n).invariants := by
  rw [BasedComplex.finrank_homology, A.betti_quotient_eq_invariant hG]
  have h := A.finrank_invariants_homologyRep_add n
  omega

/-- **The natural isomorphism `H_n(E / G) ≃ H_n(E)^G`** for `|G|` odd (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082, first step of the balanced Künneth formula):
`[y] ↦ [y ∘ orbit]`. -/
noncomputable def quotientHomologyEquiv (hG : Odd (Fintype.card G)) (n : ℕ) :
    A.quotient.Homology n ≃ₗ[F2] (A.homologyRep n).invariants :=
  LinearEquiv.ofBijective (A.quotientHomologyMap hG n)
    ⟨A.quotientHomologyMap_injective hG n,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (A.finrank_quotient_homology_eq hG n)).1 (A.quotientHomologyMap_injective hG n)⟩

/-- The natural isomorphism sends the class of `y` to the class of `y ∘ orbit`. -/
theorem coe_quotientHomologyEquiv_mk (hG : Odd (Fintype.card G)) (n : ℕ)
    (y : A.quotient.cycles n) :
    (A.quotientHomologyEquiv hG n (A.quotient.homologyMk n y) : C.Homology n) =
      C.homologyMk n ⟨A.pullback n y.val, A.pullback_mem_cycles hG y.property⟩ :=
  rfl

variable {D : BasedComplex} {actD : D.CellAction G} (B : D.IsAction actD)

/-- **`H_n(C ⊗_G D) ≃ H_n(C ⊗ D)^G`** for `|G|` odd (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1081–1082): the natural map `[y] ↦ [y ∘ orbit]` for the diagonal action. -/
noncomputable def balancedProductHomologyEquiv (hG : Odd (Fintype.card G)) (n : ℕ) :
    (A.balancedProduct B).Homology n ≃ₗ[F2] ((A.tensor B).homologyRep n).invariants :=
  (A.tensor B).quotientHomologyEquiv hG n

/-- **The balanced Künneth isomorphism from the homology of the balanced product**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082; arXiv:2012.09271), for `|G|`
odd, as one natural linear equivalence
`H_n(C ⊗_G D) ≃ ⊕_{p+q=n} H_p(C) ⊗_{𝔽₂[G]} H_q(D)`: the pullback to the invariant homology of
`C ⊗ D`, then `IsAction.balancedKunnethEquiv`. -/
noncomputable def balancedKunnethHomologyEquiv (hG : Odd (Fintype.card G)) (n : ℕ) :
    (A.balancedProduct B).Homology n ≃ₗ[F2]
      Π m : Antidiag n, ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).Coinvariants :=
  A.balancedProductHomologyEquiv B hG n ≪≫ₗ A.balancedKunnethEquiv B hG n

/-- **Naturality** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1081–1082): the class
`[y]` of a cycle of `C ⊗_G D` is sent to the image under `balancedKunnethEquiv` of the class of
its pullback `y ∘ orbit` in `H_n(C ⊗ D)^G`. -/
theorem balancedKunnethHomologyEquiv_mk (hG : Odd (Fintype.card G)) (n : ℕ)
    (y : (A.balancedProduct B).cycles n) :
    A.balancedKunnethHomologyEquiv B hG n ((A.balancedProduct B).homologyMk n y) =
      A.balancedKunnethEquiv B hG n (A.balancedProductHomologyEquiv B hG n
        ((A.balancedProduct B).homologyMk n y)) :=
  rfl

/-- **The inverse of the balanced Künneth isomorphism** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1081–1082): invariant Künneth data `t` go to the class of
`C ⊗_G D` whose pullback is the class `Σ_{p+q=n} t_{p,q}` of `C ⊗ D`. -/
theorem balancedKunnethHomologyEquiv_symm_apply (hG : Odd (Fintype.card G)) (n : ℕ)
    (t : Π m : Antidiag n,
      ((A.homologyRep m.val.1).tprod (B.homologyRep m.val.2)).invariants) :
    A.balancedProductHomologyEquiv B hG n ((A.balancedKunnethHomologyEquiv B hG n).symm
      fun m ↦ Representation.Coinvariants.mk _
        (t m : C.Homology m.val.1 ⊗[F2] D.Homology m.val.2)) =
      A.invariantsKunnethEquiv B n t := by
  rw [← A.balancedKunnethEquiv_invariantsKunnethEquiv B hG n t]
  simp only [balancedKunnethHomologyEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end BasedComplex.IsAction
