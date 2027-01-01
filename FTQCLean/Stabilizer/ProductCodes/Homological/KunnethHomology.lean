/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.Homological.KunnethCross

/-!
# The Künneth isomorphism for based complexes

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.3, L1002–1004) state the Künneth formula
`H_n(C ⊗ D) ≅ ⊕_{p+q=n} H_p(C) ⊗ H_q(D)` over `𝔽₂`. The library proves its dimension count
(`BasedComplex.betti_tensor_eq`) through normal forms, which are not natural. This file
constructs the natural isomorphism: the cross product `[z] ⊗ [w] ↦ [z × w]` of homology classes.
It is injective because cocycles dual to bases of `H_p(C)` and `H_q(D)` give cross-product
cocycles that separate the images (the pairing of homology with cohomology), and surjective by
the dimension count.

## Main definitions

* `BasedComplex.Homology C k`: the homology `H_k(C) = Z_k / B_k` as a quotient space.
* `BasedComplex.crossHom`: the cross product `H_p(C) ⊗ H_q(D) → H_{p+q}(C ⊗ D)`.
* `BasedComplex.kunnethMap`: the sum over `p + q = n` of the cross products.
* `BasedComplex.kunnethEquiv`: the Künneth isomorphism
  `⊕_{p+q=n} H_p(C) ⊗ H_q(D) ≃ H_n(C ⊗ D)`.

## Main statements

* `BasedComplex.finrank_homology`: `dim H_k(C) = C.betti k`.
* `BasedComplex.exists_cocycle`: every functional on `H_k(C)` is the pairing with a cocycle.
* `BasedComplex.kunnethMap_injective`: the cross product map is injective.
-/

open Finset Matrix Module TensorProduct

namespace BasedComplex

/-! ### Homology as a quotient space -/

section Homology

variable (C : BasedComplex)

/-- The boundaries `B_k` as a subspace of the cycles `Z_k`. -/
abbrev boundariesIn (k : ℕ) : Submodule F2 (C.cycles k) :=
  (C.boundaries k).comap (C.cycles k).subtype

/-- **The homology** `H_k(C) = Z_k / B_k` of a based complex (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §2.2.1, L244, and App. A.1, L916). -/
abbrev Homology (k : ℕ) : Type := C.cycles k ⧸ C.boundariesIn k

/-- The homology class of a cycle. -/
abbrev homologyMk (k : ℕ) : C.cycles k →ₗ[F2] C.Homology k := (C.boundariesIn k).mkQ

/-- **`dim H_k(C) = b_k(C)`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §2.2.1, L244). -/
theorem finrank_homology (k : ℕ) : finrank F2 (C.Homology k) = C.betti k := by
  have h1 : finrank F2 (C.Homology k) + finrank F2 (C.boundariesIn k) =
      finrank F2 (C.cycles k) := (C.boundariesIn k).finrank_quotient_add_finrank
  have h2 : finrank F2 (C.boundariesIn k) = finrank F2 (C.boundaries k) :=
    (Submodule.comapSubtypeEquivOfLe (C.boundaries_le_cycles k)).finrank_eq
  have h3 := C.betti_add_rank k
  rw [← finrank_boundaries] at h3
  omega

/-- A cycle has zero class exactly when it is a boundary. -/
theorem homologyMk_eq_zero_iff {k : ℕ} (z : C.cycles k) :
    C.homologyMk k z = 0 ↔ (z : C.Cell k → F2) ∈ C.boundaries k :=
  Submodule.Quotient.mk_eq_zero _

/-- **Every functional on homology is the pairing with a cocycle** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917): for `φ : H_k(C) → 𝔽₂` there is a cochain `ζ` vanishing
on the boundaries with `⟨ζ, z⟩ = φ [z]` for every cycle `z`. -/
theorem exists_cocycle {k : ℕ} (φ : C.Homology k →ₗ[F2] F2) :
    ∃ ζ : C.Cell k → F2, (∀ y, ζ ⬝ᵥ (C.d k *ᵥ y) = 0) ∧
      ∀ z : C.cycles k, ζ ⬝ᵥ (z : C.Cell k → F2) = φ (C.homologyMk k z) := by
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend (φ ∘ₗ C.homologyMk k)
  set ζ : C.Cell k → F2 := fun a => Ψ (fun b => if a = b then 1 else 0) with hζ
  have key : ∀ x, ζ ⬝ᵥ x = Ψ x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ Ψ x, dotProduct]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul, mul_comm]
  have hcyc : ∀ z : C.cycles k, Ψ z = φ (C.homologyMk k z) := fun z => by
    rw [← LinearMap.comp_apply, ← Submodule.subtype_apply, ← LinearMap.comp_apply, hΨ]
  refine ⟨ζ, fun y => ?_, fun z => by rw [key, hcyc]⟩
  have hy : C.d k *ᵥ y ∈ C.cycles k := C.boundaries_le_cycles k ⟨y, rfl⟩
  rw [key, show C.d k *ᵥ y = ((⟨_, hy⟩ : C.cycles k) : C.Cell k → F2) from rfl, hcyc,
    (C.homologyMk_eq_zero_iff _).2 ⟨y, rfl⟩, map_zero]

/-- The pairing of a cocycle with homology classes: `[z] ↦ ⟨ζ, z⟩`, for `ζ` vanishing on the
boundaries (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L916–917). -/
def pairing {k : ℕ} (ζ : C.Cell k → F2) (hζ : ∀ y, ζ ⬝ᵥ (C.d k *ᵥ y) = 0) :
    C.Homology k →ₗ[F2] F2 :=
  (C.boundariesIn k).liftQ ((dotProductBilin F2 F2 ζ) ∘ₗ (C.cycles k).subtype) <| by
    rintro z ⟨y, hy⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← show C.d k *ᵥ y = (z : C.Cell k → F2) from hy]
    exact hζ y

/-- The pairing of a cocycle with the class of a cycle is the dot product (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917). -/
@[simp] theorem pairing_mk {k : ℕ} (ζ : C.Cell k → F2) (hζ : ∀ y, ζ ⬝ᵥ (C.d k *ᵥ y) = 0)
    (z : C.cycles k) : C.pairing ζ hζ (C.homologyMk k z) = ζ ⬝ᵥ (z : C.Cell k → F2) :=
  rfl

end Homology

/-! ### The cross product of homology classes -/

section Cross

variable {C D : BasedComplex}

/-- The cross product of cycles, with values in the homology of `C ⊗ D`. -/
def crossCycles {n : ℕ} (p q : ℕ) (h : p + q = n) :
    C.cycles p →ₗ[F2] D.cycles q →ₗ[F2] (C.tensor D).Homology n :=
  LinearMap.mk₂ F2
    (fun z w => (C.tensor D).homologyMk n
      ⟨cross p q h z w, cross_mem_cycles h z.property w.property⟩)
    (fun z z' w => by
      rw [← map_add]; congr 1; exact Subtype.ext (cross_add_left h _ _ _))
    (fun c z w => by
      rw [← map_smul]; congr 1; exact Subtype.ext (cross_smul_left h _ _ _))
    (fun z w w' => by
      rw [← map_add]; congr 1; exact Subtype.ext (cross_add_right h _ _ _))
    (fun c z w => by
      rw [← map_smul]; congr 1; exact Subtype.ext (cross_smul_right h _ _ _))

/-- The cross product of cycles is the class of `z × w` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.3, L1002–1004). -/
theorem crossCycles_apply {n p q : ℕ} (h : p + q = n) (z : C.cycles p) (w : D.cycles q) :
    crossCycles p q h z w =
      (C.tensor D).homologyMk n ⟨cross p q h z w, cross_mem_cycles h z.property w.property⟩ :=
  rfl

/-- A boundary times a cycle has zero class (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
theorem crossCycles_eq_zero_left {n p q : ℕ} (h : p + q = n) (z : C.cycles p)
    (hz : z ∈ C.boundariesIn p) (w : D.cycles q) : crossCycles (D := D) p q h z w = 0 := by
  obtain ⟨y, hy⟩ := hz
  rw [crossCycles_apply, homologyMk_eq_zero_iff]
  refine ⟨cross (p + 1) q (by omega) y w, ?_⟩
  change _ = cross p q h (z : C.Cell p → F2) (w : D.Cell q → F2)
  rw [← show C.d p *ᵥ y = (z : C.Cell p → F2) from hy]
  exact (cross_d_left h y w.property).symm

/-- A cycle times a boundary has zero class (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
theorem crossCycles_eq_zero_right {n p q : ℕ} (h : p + q = n) (z : C.cycles p) (w : D.cycles q)
    (hw : w ∈ D.boundariesIn q) : crossCycles (D := D) p q h z w = 0 := by
  obtain ⟨y, hy⟩ := hw
  rw [crossCycles_apply, homologyMk_eq_zero_iff]
  refine ⟨cross p (q + 1) (by omega) z y, ?_⟩
  change _ = cross p q h (z : C.Cell p → F2) (w : D.Cell q → F2)
  rw [← show D.d q *ᵥ y = (w : D.Cell q → F2) from hy]
  exact (cross_d_right h z.property y).symm

/-- The cross product of a cycle with homology classes of `D`. -/
def crossCyclesHom {n : ℕ} (p q : ℕ) (h : p + q = n) :
    C.cycles p →ₗ[F2] D.Homology q →ₗ[F2] (C.tensor D).Homology n where
  toFun z := (D.boundariesIn q).liftQ (crossCycles p q h z) fun w hw =>
    crossCycles_eq_zero_right h z w hw
  map_add' z z' := Submodule.linearMap_qext _ <| LinearMap.ext fun w =>
    LinearMap.map_add₂ (crossCycles p q h) z z' w
  map_smul' c z := Submodule.linearMap_qext _ <| LinearMap.ext fun w =>
    LinearMap.map_smul₂ (crossCycles p q h) c z w

/-- **The cross product of homology classes** `H_p(C) × H_q(D) → H_{p+q}(C ⊗ D)`,
`([z], [w]) ↦ [z × w]` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3, L1002–1004). -/
def crossBilin {n : ℕ} (p q : ℕ) (h : p + q = n) :
    C.Homology p →ₗ[F2] D.Homology q →ₗ[F2] (C.tensor D).Homology n :=
  (C.boundariesIn p).liftQ (crossCyclesHom p q h) fun z hz =>
    Submodule.linearMap_qext _ <| LinearMap.ext fun w => crossCycles_eq_zero_left h z hz w

/-- `[z] × [w] = [z × w]` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3, L1002–1004). -/
theorem crossBilin_mk {n p q : ℕ} (h : p + q = n) (z : C.cycles p) (w : D.cycles q) :
    crossBilin p q h (C.homologyMk p z) (D.homologyMk q w) =
      (C.tensor D).homologyMk n ⟨cross p q h z w, cross_mem_cycles h z.property w.property⟩ :=
  rfl

/-- **The cross product on the tensor product of homologies**
`H_p(C) ⊗ H_q(D) → H_{p+q}(C ⊗ D)` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
def crossHom {n : ℕ} (p q : ℕ) (h : p + q = n) :
    C.Homology p ⊗[F2] D.Homology q →ₗ[F2] (C.tensor D).Homology n :=
  TensorProduct.lift (crossBilin p q h)

/-- `crossHom ([z] ⊗ [w]) = [z] × [w]` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
theorem crossHom_tmul {n p q : ℕ} (h : p + q = n) (x : C.Homology p) (y : D.Homology q) :
    crossHom p q h (x ⊗ₜ y) = crossBilin p q h x y :=
  TensorProduct.lift.tmul _ _

/-- **The Künneth map** `⊕_{p+q=n} H_p(C) ⊗ H_q(D) → H_n(C ⊗ D)`, the sum of the cross
products (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3, L1002–1004). -/
def kunnethMap (C D : BasedComplex) (n : ℕ) :
    (Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) →ₗ[F2]
      (C.tensor D).Homology n :=
  ∑ m : Antidiag n, crossHom m.val.1 m.val.2 m.add_eq ∘ₗ LinearMap.proj m

/-- The Künneth map is the sum of the cross products of the components (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.3, L1002–1004). -/
theorem kunnethMap_apply {n : ℕ}
    (t : Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) :
    kunnethMap C D n t = ∑ m : Antidiag n, crossHom m.val.1 m.val.2 m.add_eq (t m) := by
  simp only [kunnethMap, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

/-- The functional `x ⊗ y ↦ φ x · ψ y` on a tensor product. -/
def tensorFunctional {M N : Type*} [AddCommGroup M] [Module F2 M] [AddCommGroup N] [Module F2 N]
    (φ : M →ₗ[F2] F2) (ψ : N →ₗ[F2] F2) : M ⊗[F2] N →ₗ[F2] F2 :=
  TensorProduct.lift ((LinearMap.mul F2 F2).compl₁₂ φ ψ)

/-- An element of a tensor product of finite-dimensional spaces is zero if every functional
`φ ⊗ ψ` vanishes on it. -/
theorem eq_zero_of_tensorFunctional {M N : Type*} [AddCommGroup M] [Module F2 M]
    [AddCommGroup N] [Module F2 N] [FiniteDimensional F2 M] [FiniteDimensional F2 N]
    (x : M ⊗[F2] N) (hx : ∀ φ ψ, tensorFunctional φ ψ x = 0) : x = 0 := by
  set bM := Module.finBasis F2 M
  set bN := Module.finBasis F2 N
  refine (bM.tensorProduct bN).ext_elem fun ij => ?_
  have key : ∀ y : M ⊗[F2] N, (bM.tensorProduct bN).repr y ij =
      tensorFunctional (bM.coord ij.1) (bN.coord ij.2) y := fun y => by
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Basis.tensorProduct_repr_tmul_apply, tensorFunctional, TensorProduct.lift.tmul]
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', Basis.coord_apply, smul_eq_mul,
        mul_comm]
    | add a b ha hb =>
      rw [map_add, Finsupp.add_apply, ha, hb, map_add]
  rw [map_zero, Finsupp.zero_apply, key, hx]

/-- The pairing of the cross product of two cocycles with the cross product of two homology
classes: `⟨ζ × ω, [z × w]⟩ = ⟨ζ, z⟩ ⟨ω, w⟩` in the same block, `0` in different blocks. -/
theorem pairing_cross_crossHom {n p q p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n)
    {ζ : C.Cell p → F2} {ω : D.Cell q → F2} (hζ : ∀ y, ζ ⬝ᵥ (C.d p *ᵥ y) = 0)
    (hω : ∀ y, ω ⬝ᵥ (D.d q *ᵥ y) = 0) :
    (C.tensor D).pairing (cross p q h ζ ω) (cross_dotProduct_d h hζ hω) ∘ₗ
        crossHom p' q' h' =
      if hb : blk p q h = blk p' q' h' then
        (by
          obtain ⟨rfl, rfl⟩ : p = p' ∧ q = q' := by
            have := congrArg Subtype.val hb
            simpa only [Prod.mk.injEq] using this
          exact tensorFunctional (C.pairing ζ hζ) (D.pairing ω hω))
      else 0 := by
  refine TensorProduct.ext' fun x y => ?_
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  split_ifs with hb
  · obtain ⟨rfl, rfl⟩ : p = p' ∧ q = q' := by
      have := congrArg Subtype.val hb
      simpa only [Prod.mk.injEq] using this
    rw [LinearMap.comp_apply, crossHom_tmul]
    change (C.tensor D).pairing _ _ (crossBilin p q h (C.homologyMk p z) (D.homologyMk q w)) = _
    rw [crossBilin_mk, pairing_mk, cross_dotProduct_cross]
    rfl
  · rw [LinearMap.comp_apply, crossHom_tmul, LinearMap.zero_apply]
    change (C.tensor D).pairing _ _ (crossBilin p' q' h' (C.homologyMk p' z)
      (D.homologyMk q' w)) = _
    rw [crossBilin_mk, pairing_mk, cross_dotProduct_cross_of_ne h h' hb]

/-- The pairing of the cross product of two cocycles with the image of the Künneth map picks
out the component in its own block (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
theorem pairing_cross_kunnethMap {n : ℕ} (m₀ : Antidiag n) {ζ : C.Cell m₀.val.1 → F2}
    {ω : D.Cell m₀.val.2 → F2} (hζ : ∀ y, ζ ⬝ᵥ (C.d m₀.val.1 *ᵥ y) = 0)
    (hω : ∀ y, ω ⬝ᵥ (D.d m₀.val.2 *ᵥ y) = 0)
    (t : Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) :
    (C.tensor D).pairing (cross m₀.val.1 m₀.val.2 m₀.add_eq ζ ω)
        (cross_dotProduct_d m₀.add_eq hζ hω) (kunnethMap C D n t) =
      tensorFunctional (C.pairing ζ hζ) (D.pairing ω hω) (t m₀) := by
  rw [kunnethMap_apply, map_sum, Finset.sum_eq_single m₀]
  · have := pairing_cross_crossHom m₀.add_eq m₀.add_eq hζ hω
    rw [dite_eq_left rfl] at this
    exact LinearMap.congr_fun this (t m₀)
  · intro m _ hm
    have := pairing_cross_crossHom m₀.add_eq m.add_eq hζ hω
    rw [dite_eq_right (fun e => hm (Subtype.ext (congrArg Subtype.val e)).symm)] at this
    exact LinearMap.congr_fun this (t m)
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- **The Künneth map is injective** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): an element of `⊕ H_p(C) ⊗ H_q(D)` whose cross product is a boundary is zero, since
the cross products `ζ × ω` of cocycles pair with its image as `ζ ⊗ ω` with its components. -/
theorem kunnethMap_injective (C D : BasedComplex) (n : ℕ) :
    Function.Injective (kunnethMap C D n) := by
  refine (injective_iff_map_eq_zero (kunnethMap C D n)).2 fun t ht => ?_
  funext m₀
  refine eq_zero_of_tensorFunctional (t m₀) fun φ ψ => ?_
  obtain ⟨ζ, hζ, hζz⟩ := C.exists_cocycle φ
  obtain ⟨ω, hω, hωw⟩ := D.exists_cocycle ψ
  have hφ : C.pairing ζ hζ = φ :=
    Submodule.linearMap_qext _ (LinearMap.ext fun z => hζz z)
  have hψ : D.pairing ω hω = ψ :=
    Submodule.linearMap_qext _ (LinearMap.ext fun w => hωw w)
  rw [← hφ, ← hψ, ← pairing_cross_kunnethMap m₀ hζ hω t, ht, map_zero]

/-- The dimension of `⊕_{p+q=n} H_p(C) ⊗ H_q(D)` is `Σ_{p+q=n} b_p(C) b_q(D) = b_n(C ⊗ D)`
(`BasedComplex.betti_tensor_eq`). -/
theorem finrank_kunnethDomain (C D : BasedComplex) (n : ℕ) :
    finrank F2 (Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) =
      finrank F2 ((C.tensor D).Homology n) := by
  have hpi := Module.finrank_pi_fintype (R := F2)
    (M := fun m : Antidiag n => C.Homology m.val.1 ⊗[F2] D.Homology m.val.2)
  rw [hpi, finrank_homology, betti_tensor_eq,
    ← Finset.sum_coe_sort (antidiagonal n)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Module.finrank_tensorProduct, finrank_homology, finrank_homology]

/-- **The Künneth map is bijective** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004): injective, between spaces of the same dimension. -/
theorem kunnethMap_bijective (C D : BasedComplex) (n : ℕ) :
    Function.Bijective (kunnethMap C D n) :=
  ⟨kunnethMap_injective C D n,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := kunnethMap C D n)
      (finrank_kunnethDomain C D n)).1 (kunnethMap_injective C D n)⟩

/-- **The Künneth isomorphism** `⊕_{p+q=n} H_p(C) ⊗ H_q(D) ≅ H_n(C ⊗ D)` over `𝔽₂`, given by
the cross product `[z] ⊗ [w] ↦ [z × w]` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
noncomputable def kunnethEquiv (C D : BasedComplex) (n : ℕ) :
    (Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) ≃ₗ[F2]
      (C.tensor D).Homology n :=
  LinearEquiv.ofBijective (kunnethMap C D n) (kunnethMap_bijective C D n)

/-- The Künneth isomorphism is the Künneth map (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.3,
L1002–1004). -/
@[simp] theorem kunnethEquiv_apply (C D : BasedComplex) (n : ℕ)
    (t : Π m : Antidiag n, C.Homology m.val.1 ⊗[F2] D.Homology m.val.2) :
    kunnethEquiv C D n t = kunnethMap C D n t :=
  rfl

end Cross

end BasedComplex
