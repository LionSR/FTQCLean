/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.Homological.KunnethHomology
import FTQCLean.Classical.Dual

/-!
# Cohomology of a based complex and its pairing with homology

Breuckmann–Eberhardt (arXiv:2103.06309v2, App. A.1, L911–917) define the cohomology
`H^i = Z^i / B^i` of the dual complex, note `B^i = Z_i^⊥` (and `Z^i = B_i^⊥`), and conclude that
`H_i` and `H^i` are nondegenerately paired by `([ζ], [z]) ↦ ⟨ζ, z⟩`, so `dim H_i = dim H^i`.
This file proves these statements for every degree of a based complex.

## Main definitions

* `BasedComplex.cocycles`, `BasedComplex.coboundaries`: `Z^k = ker ∂_{k+1}ᵀ`,
  `B^k = im ∂_kᵀ` (`0` for `k = 0`).
* `BasedComplex.Cohomology`: `H^k(C) = Z^k / B^k`.
* `BasedComplex.homologyPairing`: the pairing `H^k(C) × H_k(C) → 𝔽₂`.

## Main statements

* `BasedComplex.coboundaries_succ_eq_dual`: `B^{i+1} = Z_{i+1}^⊥`.
* `BasedComplex.cocycles_eq_dual`: `Z^k = B_k^⊥`.
* `BasedComplex.homologyPairing_left_nondegenerate`,
  `BasedComplex.homologyPairing_right_nondegenerate`: the pairing is nondegenerate.
* `BasedComplex.finrank_cohomology`: `dim H^k(C) = dim H_k(C) = b_k(C)`.
-/

open Finset Matrix Module

namespace BasedComplex

variable (C : BasedComplex)

/-- **The cocycles** `Z^k = ker ∂_{k+1}ᵀ` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1,
L911–914): the cochains vanishing on the boundaries. -/
def cocycles (k : ℕ) : Submodule F2 (C.Cell k → F2) :=
  LinearMap.ker (C.d k)ᵀ.mulVecLin

/-- **The coboundaries** `B^k = im ∂_kᵀ`, and `B^0 = 0` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L911–914). -/
def coboundaries : (k : ℕ) → Submodule F2 (C.Cell k → F2)
  | 0 => ⊥
  | i + 1 => LinearMap.range (C.d i)ᵀ.mulVecLin

/-- A cochain is a cocycle exactly when it vanishes on the boundaries. -/
theorem mem_cocycles_iff {k : ℕ} {ζ : C.Cell k → F2} :
    ζ ∈ C.cocycles k ↔ ∀ y, ζ ⬝ᵥ (C.d k *ᵥ y) = 0 := by
  change (C.d k)ᵀ *ᵥ ζ = 0 ↔ _
  rw [mulVec_transpose]
  constructor
  · intro h y
    rw [dotProduct_mulVec, h, zero_dotProduct]
  · intro h
    funext a
    have := h (Pi.single a 1)
    rwa [dotProduct_mulVec, dotProduct_single, mul_one] at this

/-- `B^k ⊆ Z^k` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L911–914). -/
theorem coboundaries_le_cocycles : ∀ k, C.coboundaries k ≤ C.cocycles k
  | 0 => bot_le
  | i + 1 => by
    rintro _ ⟨c, rfl⟩
    change (C.d (i + 1))ᵀ *ᵥ ((C.d i)ᵀ *ᵥ c) = 0
    rw [mulVec_mulVec, ← transpose_mul, C.sq i, transpose_zero, zero_mulVec]

/-- **`Z^k = B_k^⊥`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L916). -/
theorem cocycles_eq_dual (k : ℕ) : C.cocycles k = LinearCode.dual (C.boundaries k) := by
  ext ζ
  rw [mem_cocycles_iff, LinearCode.mem_dual]
  constructor
  · rintro h _ ⟨y, rfl⟩
    rw [dotProduct_comm]
    exact h y
  · intro h y
    rw [dotProduct_comm]
    exact h _ ⟨y, rfl⟩

/-- **`B^{i+1} = Z_{i+1}^⊥`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L916). -/
theorem coboundaries_succ_eq_dual (i : ℕ) :
    C.coboundaries (i + 1) = LinearCode.dual (C.cycles (i + 1)) := by
  change LinearMap.range (C.d i)ᵀ.mulVecLin = LinearCode.dual (LinearCode.ofCheck (C.d i))
  rw [LinearCode.dual_ofCheck]
  ext ζ
  rw [LinearCode.mem_ofGenerator, LinearMap.mem_range]
  simp only [mulVecLin_apply, mulVec_transpose]

/-- `B^0 = Z_0^⊥ = 0`, since every `0`-chain is a cycle. -/
theorem coboundaries_zero_eq_dual : C.coboundaries 0 = LinearCode.dual (C.cycles 0) := by
  refine le_antisymm bot_le fun ζ hζ => ?_
  rw [LinearCode.mem_dual] at hζ
  change ζ = 0
  funext a
  have := hζ (Pi.single a 1) Submodule.mem_top
  rwa [single_dotProduct, one_mul] at this

/-- **`B^k = Z_k^⊥`** in every degree (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1,
L916). -/
theorem coboundaries_eq_dual : ∀ k, C.coboundaries k = LinearCode.dual (C.cycles k)
  | 0 => C.coboundaries_zero_eq_dual
  | i + 1 => C.coboundaries_succ_eq_dual i

/-- The coboundaries as a subspace of the cocycles. -/
abbrev coboundariesIn (k : ℕ) : Submodule F2 (C.cocycles k) :=
  (C.coboundaries k).comap (C.cocycles k).subtype

/-- **The cohomology** `H^k(C) = Z^k / B^k` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§2.2.1, L244, and App. A.1, L911–914). -/
abbrev Cohomology (k : ℕ) : Type := C.cocycles k ⧸ C.coboundariesIn k

/-- The pairing of cocycles with cycles. -/
def cocycleCyclePairing (k : ℕ) : C.cocycles k →ₗ[F2] C.cycles k →ₗ[F2] F2 :=
  (dotProductBilin F2 F2).compl₁₂ (C.cocycles k).subtype (C.cycles k).subtype

/-- The pairing of a cocycle and a cycle is the dot product (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917). -/
theorem cocycleCyclePairing_apply (k : ℕ) (ζ : C.cocycles k) (z : C.cycles k) :
    C.cocycleCyclePairing k ζ z = (ζ : C.Cell k → F2) ⬝ᵥ (z : C.Cell k → F2) :=
  rfl

/-- A cocycle vanishes on boundaries (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1,
L916–917). -/
theorem cocycleCyclePairing_boundary {k : ℕ} (ζ : C.cocycles k) (z : C.cycles k)
    (hz : z ∈ C.boundariesIn k) : C.cocycleCyclePairing k ζ z = 0 := by
  obtain ⟨y, hy⟩ := hz
  rw [cocycleCyclePairing_apply, ← show C.d k *ᵥ y = (z : C.Cell k → F2) from hy]
  exact (C.mem_cocycles_iff.1 ζ.property) y

/-- A coboundary vanishes on cycles, since `B^k = Z_k^⊥` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917). -/
theorem cocycleCyclePairing_coboundary {k : ℕ} (ζ : C.cocycles k) (hζ : ζ ∈ C.coboundariesIn k)
    (z : C.cycles k) : C.cocycleCyclePairing k ζ z = 0 := by
  have h := (C.coboundaries_eq_dual k).le hζ
  rw [LinearCode.mem_dual] at h
  rw [cocycleCyclePairing_apply, dotProduct_comm]
  exact h _ z.property

/-- The pairing of cocycles with homology classes. -/
def cocycleHomologyPairing (k : ℕ) : C.cocycles k →ₗ[F2] C.Homology k →ₗ[F2] F2 where
  toFun ζ := (C.boundariesIn k).liftQ (C.cocycleCyclePairing k ζ) fun z hz =>
    C.cocycleCyclePairing_boundary ζ z hz
  map_add' ζ ζ' := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    LinearMap.map_add₂ (C.cocycleCyclePairing k) ζ ζ' z
  map_smul' c ζ := Submodule.linearMap_qext _ <| LinearMap.ext fun z =>
    LinearMap.map_smul₂ (C.cocycleCyclePairing k) c ζ z

/-- **The pairing of cohomology with homology**, `([ζ], [z]) ↦ ⟨ζ, z⟩` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917). -/
def homologyPairing (k : ℕ) : C.Cohomology k →ₗ[F2] C.Homology k →ₗ[F2] F2 :=
  (C.coboundariesIn k).liftQ (C.cocycleHomologyPairing k) fun ζ hζ =>
    Submodule.linearMap_qext _ <| LinearMap.ext fun z => C.cocycleCyclePairing_coboundary ζ hζ z

/-- `⟨[ζ], [z]⟩ = ζ ⬝ z` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L916–917). -/
@[simp] theorem homologyPairing_mk (k : ℕ) (ζ : C.cocycles k) (z : C.cycles k) :
    C.homologyPairing k ((C.coboundariesIn k).mkQ ζ) (C.homologyMk k z) =
      (ζ : C.Cell k → F2) ⬝ᵥ (z : C.Cell k → F2) :=
  rfl

/-- **The pairing is nondegenerate on the homology side** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917): a class pairing to zero with every cohomology class is
zero. -/
theorem homologyPairing_right_nondegenerate {k : ℕ} (x : C.Homology k)
    (hx : ∀ ξ, C.homologyPairing k ξ x = 0) : x = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff F2]
  intro φ
  obtain ⟨ζ, hζ, hζz⟩ := C.exists_cocycle φ
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  have h := hx ((C.coboundariesIn k).mkQ ⟨ζ, C.mem_cocycles_iff.2 hζ⟩)
  change C.homologyPairing k _ (C.homologyMk k z) = 0 at h
  rw [homologyPairing_mk, hζz] at h
  exact h

/-- **The pairing is nondegenerate on the cohomology side** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.1, L916–917, from `B^k = Z_k^⊥`): a cohomology class pairing to zero
with every homology class is zero. -/
theorem homologyPairing_left_nondegenerate {k : ℕ} (ξ : C.Cohomology k)
    (hξ : ∀ x, C.homologyPairing k ξ x = 0) : ξ = 0 := by
  induction ξ using Submodule.Quotient.induction_on with | _ ζ => ?_
  rw [Submodule.Quotient.mk_eq_zero]
  change (ζ : C.Cell k → F2) ∈ C.coboundaries k
  rw [coboundaries_eq_dual, LinearCode.mem_dual]
  intro z hz
  have h := hξ (C.homologyMk k ⟨z, hz⟩)
  change C.homologyPairing k ((C.coboundariesIn k).mkQ ζ) (C.homologyMk k ⟨z, hz⟩) = 0 at h
  rw [homologyPairing_mk, dotProduct_comm] at h
  exact h

/-- **`dim H^k(C) = dim H_k(C)`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L917):
the nondegenerate pairing embeds each space into the dual of the other. -/
theorem finrank_cohomology_eq_finrank_homology (k : ℕ) :
    finrank F2 (C.Cohomology k) = finrank F2 (C.Homology k) := by
  have hL : Function.Injective (C.homologyPairing k) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
    exact C.homologyPairing_left_nondegenerate ξ fun x => by rw [hξ, LinearMap.zero_apply]
  have hR : Function.Injective (C.homologyPairing k).flip := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    exact C.homologyPairing_right_nondegenerate x fun ξ => by
      rw [← LinearMap.flip_apply (C.homologyPairing k) ξ x, hx, LinearMap.zero_apply]
  have h1 := LinearMap.finrank_le_finrank_of_injective hL
  have h2 := LinearMap.finrank_le_finrank_of_injective hR
  rw [Subspace.dual_finrank_eq] at h1 h2
  exact le_antisymm h1 h2

/-- **`dim H^k(C) = b_k(C)`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.1, L917). -/
theorem finrank_cohomology (k : ℕ) : finrank F2 (C.Cohomology k) = C.betti k := by
  rw [finrank_cohomology_eq_finrank_homology, finrank_homology]

end BasedComplex
