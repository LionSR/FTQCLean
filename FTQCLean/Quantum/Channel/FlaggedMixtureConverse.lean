/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.RegularizedConverse
import FTQCLean.Quantum.Channel.ErasureAchievability

/-!
# Mixtures of the identity with an antidegradable channel, and `Q(D_p) ≤ 1 - 4p`

`FTQCLean.Quantum.Channel.RegularizedConverse` bounds the quantum capacity of the depolarizing
channel `D_p` (each Pauli error with probability `p/3`) by `1 - 8p/3`, because `D_p` is a
degraded erasure channel. This file proves the sharper bound

  `Q(D_p) ≤ 1 - 4p`   for `0 ≤ p ≤ 1/4`

(`quantumCapacity_depolarizingChannel_le_one_sub_four_mul`), and hence
`Q(D_p) ≤ max(0, 1 - 4p)` on the whole range (`quantumCapacity_depolarizingChannel_le_max`).
It is the bound of Bruß, DiVincenzo, Ekert, Fuchs, Macchiavello and Smolin and of Cerf, which
writes `D_p = (1 - 4p) id + 4p D_{1/4}` (`map_depolarizingChannel_eq_mix2`) with `D_{1/4}`
antidegradable: it has a symmetric extension, the universal `1 → 2` cloner
(`isSymmExt_clonerExt`).

## The general statement

For a channel `N` on a `d`-dimensional system with `N = t id + (1 - t) A` and `A` a channel with
a symmetric extension `Γ` (`IsSymmExt Γ A`),

  `Q(N) ≤ t log₂ d`   (`quantumCapacity_le_of_mix`),

through the regularized coherent-information converse `Q(N) ≤ regCohInfo N / log 2`
(`quantumCapacity_le_regCohInfo`). For every `n`, every reference `R` and every state `ρ` of
`n` inputs and `R`, the coherent information of the output of `N^{⊗n}` is at most `t n log d`
(`outCohInfo_tensorPow_le_of_mix`):

* **Patterns.** `N^{⊗n} = ∑_S t^{|S|} (1 - t)^{n - |S|} id_S ⊗ A_{Sᶜ}` (`map_pi_mix2`); this is
  the flagged channel `t id ⊕ (1 - t) A` with the flags traced out.
* **Concavity.** The conditional entropy is concave (`sum_mul_refCondEntropy_le`, from QICLean's
  `Entropy.sum_conditionalEntropy_le`, i.e. strong subadditivity), so the coherent information of
  the mixture is at most the average of the coherent informations of the patterns. This is the
  flagged-channel step: the receiver of the flagged channel could only do better.
* **One pattern.** `-S(R | B_S B'_{Sᶜ}) ≤ |S| log d` (`neg_refCondEntropy_blockExt_pattern_le`).
  After regrouping the sites into `S` and `Sᶜ` (`map_pi_split`), subadditivity gives
  `-S(R | B_S B') ≤ S(B_S) - S(R B_S | B')`, and `S(R B_S | B') ≥ 0` because `A^{⊗Sᶜ}` has the
  symmetric extension `Γ^{⊗Sᶜ}` (`IsSymmExt.pi`) and the reference `R B_S` is arbitrary
  (`refCondEntropy_blockExt_nonneg`).
* **Antidegradable channels.** If `Γ` extends `N` symmetrically, the two copies `B₁`, `B₂` have
  the same joint state with any reference `X`, and **weak monotonicity**
  `S(B₁) + S(B₂) ≤ S(B₁X) + S(B₂X)` (`weak_monotonicity`) gives `S(X | B) ≥ 0`. Weak monotonicity
  is proved from strong subadditivity by purifying the state with its square root
  (`ConditionalMovement.QuantumSSA.traceEntropy_gram`).
* **Averaging.** `∑_S t^{|S|} (1 - t)^{n - |S|} |S| = t n` (`sum_erasureWeight_mul_card`).

The coherent-information bound then passes to `Q⁽¹⁾(N^{⊗n})` (`chanCohInfo_tensorPow_le_of_mix`)
and to `regCohInfo N` (`regCohInfo_le_of_mix`).

## Scope

* Only antidegradable channels with an explicit symmetric extension are treated; for `D_p` this
  is the cloner of `NoCloningCapacity`. The bound is not tight: sharper upper bounds on `Q(D_p)`
  are known (e.g. Smith–Smolin 2008, and Leditzky–Leung–Smith 2018 for low noise), and the
  quantum capacity of `D_p` is unknown.
  The hashing rate itself, for stabilizer codes on Pauli channels, is
  `FTQCLean.Stabilizer.HashingBound`.
* The flagged channel itself is not constructed: the flag is replaced by the concavity of the
  conditional entropy, which is the entropic content of "the receiver knows the flag".

## Sources

D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello, J. A. Smolin, *Optimal
universal and state-dependent quantum cloning*, Phys. Rev. A 57 (1998) 2368; N. J. Cerf,
*Pauli cloning of a quantum bit*, Phys. Rev. Lett. 84 (2000) 4497; G. Smith, J. A. Smolin,
*Additive extensions of a quantum channel*, IEEE ITW (2008); M. M. Wilde, *Quantum Information
Theory*, 2nd ed., Sections 11.7 (weak monotonicity), 13.6.2 (antidegradable channels) and 24.7;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Chapter 19.

## Main definitions

* `margFirst`, `margSecond`: the two marginals `Y₁X`, `Y₂X` of a matrix on `(Y₁ × Y₂) × X`.
* `prodRefEquiv`: moving the first output factor into the reference.
* `symmExtPi Γ`: the product of channels `Γᵢ : α → β × β`, regrouped.
* `patternChannel K L S`: `K` on `S`, `L` elsewhere.

## Main statements

* `weak_monotonicity`: `S(Y₁) + S(Y₂) ≤ S(Y₁X) + S(Y₂X)`.
* `refCondEntropy_blockExt_nonneg`: channels with a symmetric extension have `I(X⟩B) ≤ 0`.
* `neg_refCondEntropy_blockExt_prod_le`: `I(R⟩B₁B₂) ≤ log |B₁|` for `id ⊗ N`, `N` antidegradable.
* `map_pi_split`, `IsSymmExt.pi`: splitting products of channels; products of extensions.
* `neg_refCondEntropy_blockExt_pattern_le`: one pattern.
* `map_pi_mix2`: the tensor power of a mixture as a mixture of patterns.
* `sum_mul_refCondEntropy_le`: concavity of `S(R | B)`.
* `outCohInfo_tensorPow_le_of_mix`, `chanCohInfo_tensorPow_le_of_mix`, `regCohInfo_le_of_mix`,
  `quantumCapacity_le_of_mix`: **`Q(t id + (1 - t) A) ≤ t log₂ d`**.
* `map_depolarizingChannel_eq_mix2`: `D_p = (1 - 4p) id + 4p D_{1/4}`.
* `quantumCapacity_depolarizingChannel_le_one_sub_four_mul`: **`Q(D_p) ≤ 1 - 4p`**.
* `quantumCapacity_depolarizingChannel_le_max`: `Q(D_p) ≤ max(0, 1 - 4p)` for `0 ≤ p ≤ 1`.
-/

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Weak monotonicity -/

section WeakMonotonicity

variable {Y₁ Y₂ X : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
  [Fintype X] [DecidableEq X]

/-- The marginal on the first copy and `X` of a matrix on `(Y₁ × Y₂) × X`. -/
def margFirst (ω : Matrix ((Y₁ × Y₂) × X) ((Y₁ × Y₂) × X) ℂ) : Matrix (Y₁ × X) (Y₁ × X) ℂ :=
  Matrix.of fun a b ↦ ∑ y, ω ((a.1, y), a.2) ((b.1, y), b.2)

/-- The marginal on the second copy and `X` of a matrix on `(Y₁ × Y₂) × X`. -/
def margSecond (ω : Matrix ((Y₁ × Y₂) × X) ((Y₁ × Y₂) × X) ℂ) : Matrix (Y₂ × X) (Y₂ × X) ℂ :=
  Matrix.of fun a b ↦ ∑ y, ω ((y, a.1), a.2) ((y, b.1), b.2)

/-- The regrouping `(Y₁ × Y₂) × X ≃ Y₂ × (Y₁ × X)`. -/
def firstEquiv (Y₁ Y₂ X : Type) : (Y₁ × Y₂) × X ≃ Y₂ × (Y₁ × X) where
  toFun a := (a.1.2, (a.1.1, a.2))
  invFun a := ((a.2.1, a.1), a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem margFirst_eq (ω : Matrix ((Y₁ × Y₂) × X) ((Y₁ × Y₂) × X) ℂ) :
    margFirst ω = ptrL (reindexHom (firstEquiv Y₁ Y₂ X) ω) := by
  ext a b
  rfl

theorem margSecond_eq (ω : Matrix ((Y₁ × Y₂) × X) ((Y₁ × Y₂) × X) ℂ) :
    margSecond ω = ptrL (reindexHom (Equiv.prodAssoc Y₁ Y₂ X) ω) := by
  ext a b
  rfl

/-- **Weak monotonicity** `S(Y₁) + S(Y₂) ≤ S(Y₁X) + S(Y₂X)`, for every positive semidefinite
matrix on `(Y₁ × Y₂) × X`. The proof purifies `ω` by its square root `C` (a pure state of
`Y₁ Y₂ X` and a copy `P` of the whole system) and applies strong subadditivity to the systems
`P`, `Y₁`, `X`: `S(PY₁X) + S(Y₁) ≤ S(PY₁) + S(Y₁X)`, where `S(PY₁X) = S(Y₂)` and
`S(PY₁) = S(Y₂X)` are entropies of complementary parts of the pure state. -/
theorem weak_monotonicity [Nonempty Y₁] [Nonempty Y₂] [Nonempty X]
    {ω : Matrix ((Y₁ × Y₂) × X) ((Y₁ × Y₂) × X) ℂ}
    (hω : ω.PosSemidef) :
    traceEntropy (ptrR (margFirst ω)) + traceEntropy (ptrR (margSecond ω)) ≤
      traceEntropy (margFirst ω) + traceEntropy (margSecond ω) := by
  classical
  set C := CFC.sqrt ω with hCdef
  have hC : C * Cᴴ = ω := by
    have hs : Cᴴ = C :=
      (show C.IsHermitian from (CFC.sqrt_nonneg ω).isSelfAdjoint).eq
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ω hω.nonneg
  have hF : (margFirst ω).PosSemidef := by
    rw [margFirst_eq]
    exact ConditionalMovement.QuantumSSA.ptrL_posSemidef
      (ConditionalMovement.QuantumSSA.reindexHom_posSemidef _ hω)
  have hS : (margSecond ω).PosSemidef := by
    rw [margSecond_eq]
    exact ConditionalMovement.QuantumSSA.ptrL_posSemidef
      (ConditionalMovement.QuantumSSA.reindexHom_posSemidef _ hω)
  have hCe : ∀ u v, ∑ t, C u t * star (C v t) = ω u v := fun u v ↦ by
    rw [← hC, Matrix.mul_apply]
    rfl
  -- the state of `P`, `Y₁`, `X`
  set D : Matrix ((((Y₁ × Y₂) × X) × Y₁) × X) Y₂ ℂ := Matrix.of fun a y ↦ C ((a.1.2, y), a.2) a.1.1
  set A := D * Dᴴ
  have hA : A.PosSemidef := posSemidef_self_mul_conjTranspose D
  have hssa := ConditionalMovement.QuantumSSA.strong_subadditivity hA
  -- `S(PY₁X) = S(Y₂)`
  have h1 : traceEntropy A = traceEntropy (ptrR (margSecond ω)) := by
    have hm : Dᴴ * D = (ptrR (margSecond ω)).transpose := by
      ext y y'
      simp only [D, Matrix.mul_apply, conjTranspose_apply, of_apply, transpose_apply, ptrR,
        margSecond, ← hCe]
      conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext y₁; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
      simp only [mul_comm (star _)]
    rw [ConditionalMovement.QuantumSSA.traceEntropy_gram, hm,
      ConditionalMovement.QuantumSSA.traceEntropy_transpose
        (ConditionalMovement.QuantumSSA.ptrR_posSemidef hS).isHermitian]
  -- `S(PY₁) = S(Y₂X)`
  have h2 : traceEntropy (ptrR A) = traceEntropy (margSecond ω) := by
    set E : Matrix ((((Y₁ × Y₂) × X) × Y₁)) (Y₂ × X) ℂ :=
      Matrix.of fun a b ↦ C ((a.2, b.1), b.2) a.1
    have hE : ptrR A = E * Eᴴ := by
      ext a b
      simp only [A, D, E, ptrR, Matrix.mul_apply, conjTranspose_apply, of_apply,
        Fintype.sum_prod_type]
      exact Finset.sum_comm
    have hm : Eᴴ * E = (margSecond ω).transpose := by
      ext a b
      simp only [E, Matrix.mul_apply, conjTranspose_apply, of_apply, transpose_apply, margSecond,
        ← hCe]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [mul_comm (star _)]
    rw [hE, ConditionalMovement.QuantumSSA.traceEntropy_gram, hm,
      ConditionalMovement.QuantumSSA.traceEntropy_transpose hS.isHermitian]
  -- the marginal on `Y₁ X`
  have h3 : ptrL (ConditionalMovement.QuantumSSA.assocMatrix A) = margFirst ω := by
    ext ⟨y₁, x⟩ ⟨y₁', x'⟩
    change ∑ t, A ((t, y₁), x) ((t, y₁'), x') = _
    simp only [A, D, margFirst, Matrix.mul_apply, conjTranspose_apply, of_apply, ← hCe]
    exact Finset.sum_comm
  rw [h1, h2, h3] at hssa
  linarith

end WeakMonotonicity

/-- The regrouping `(b × c) × R ≃ c × (b × R)` that moves the first factor into the
reference. -/
def prodRefEquiv (b c R : Type) : (b × c) × R ≃ c × (b × R) where
  toFun a := (a.1.2, (a.1.1, a.2))
  invFun a := ((a.2.1, a.1), a.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Channels with a symmetric extension have nonpositive coherent information -/

section Antidegradable

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **A channel with a symmetric extension has nonpositive coherent information**, for every
input state and every reference `X`: `S(X | B) ≥ 0` for the output of `N ⊗ id_X`. The two
copies `B₁`, `B₂` of the output of the extension have the same joint state with `X`, so weak
monotonicity `S(B₁) + S(B₂) ≤ S(B₁X) + S(B₂X)` gives `S(B) ≤ S(BX)`. -/
theorem refCondEntropy_blockExt_nonneg [Nonempty β] {N : KrausFamily α β}
    {Γ : KrausFamily α (β × β)} (hΓ : IsSymmExt Γ N) {X : Type} [Fintype X] [DecidableEq X]
    [Nonempty X] {σ : Matrix (α × X) (α × X) ℂ} (hσ : σ.PosSemidef) :
    0 ≤ refCondEntropy (blockExt N.map X σ) := by
  have hω : (blockExt Γ.map X σ).PosSemidef := IndependentNoise.posSemidef_blockExt _ hσ
  have h1 : margFirst (blockExt Γ.map X σ) = blockExt N.map X σ := by
    ext ⟨y, x⟩ ⟨y', x'⟩
    simp only [margFirst, of_apply, IndependentNoise.blockExt_apply, ← hΓ.left,
      partialTraceRight_apply]
  have h2 : margSecond (blockExt Γ.map X σ) = blockExt N.map X σ := by
    ext ⟨y, x⟩ ⟨y', x'⟩
    simp only [margSecond, of_apply, IndependentNoise.blockExt_apply, ← hΓ.right,
      partialTraceLeft_apply]
  have h := weak_monotonicity hω
  rw [h1, h2] at h
  unfold refCondEntropy
  linarith

end Antidegradable

/-! ### Products over the sites -/

section PiSplit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type} (p : ι → Prop) [DecidablePred p]

omit [DecidableEq ι] in
/-- A product operator over the sites, with the sites split by a predicate `p`, is the
Kronecker product of the product operators over the two parts. -/
theorem piKron_submatrix_split (A : ∀ i, Matrix (X i) (Y i) ℂ) :
    (piKronecker A).submatrix (Equiv.piEquivPiSubtypeProd p X).symm
        (Equiv.piEquivPiSubtypeProd p Y).symm =
      piKronecker (fun i : {i // p i} ↦ A i) ⊗ₖ piKronecker (fun i : {i // ¬p i} ↦ A i) := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [submatrix_apply, piKronecker_apply, kroneckerMap_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Equiv.piEquivPiSubtypeProd, i.property]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Equiv.piEquivPiSubtypeProd, i.property]

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (Y i)]

omit [∀ i, DecidableEq (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] in
/-- **Splitting a product channel**: after regrouping the sites into those that satisfy `p`
and the others, the product `⨂ᵢ Kᵢ` is the tensor product of the two partial products. -/
theorem map_pi_split (K : ∀ i, KrausFamily (X i) (Y i)) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (ManyBody.prodFamily K).map ρ =
      (((ManyBody.prodFamily fun i : {i // p i} ↦ K i).prod
          (ManyBody.prodFamily fun i : {i // ¬p i} ↦ K i)).map
        (ρ.submatrix (Equiv.piEquivPiSubtypeProd p X).symm
          (Equiv.piEquivPiSubtypeProd p X).symm)).submatrix
        (Equiv.piEquivPiSubtypeProd p Y) (Equiv.piEquivPiSubtypeProd p Y) := by
  classical
  set eX := Equiv.piEquivPiSubtypeProd p X
  set eY := Equiv.piEquivPiSubtypeProd p Y
  have h := IndependentNoise.linearMap_ext_single (L := (ManyBody.prodFamily K).map)
    (L' := (reindexLinearEquiv ℂ ℂ eY.symm eY.symm).toLinearMap ∘ₗ
      ((ManyBody.prodFamily fun i : {i // p i} ↦ K i).prod
          (ManyBody.prodFamily fun i : {i // ¬p i} ↦ K i)).map ∘ₗ
      (reindexLinearEquiv ℂ ℂ eX eX).toLinearMap) fun x x' ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_reindexLinearEquiv,
      reindex_apply, Equiv.symm_symm]
    rw [Matrix.single_eq_piKronecker, ManyBody.map_prodFamily_piKronecker, piKron_submatrix_split,
      KrausFamily.map_prod, ManyBody.map_prodFamily_piKronecker,
      ManyBody.map_prodFamily_piKronecker,
      ← piKron_submatrix_split p (fun i ↦ (K i).map (Matrix.single (x i) (x' i) 1)),
      submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  exact congrArg (· ρ) h

end PiSplit

/-! ### Symmetric extensions of products -/

section SymmExtPi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- A product of channels `Γᵢ : α → β × β` over the sites, with the outputs regrouped into the
first copies and the second copies. -/
def symmExtPi (Γ : ι → KrausFamily α (β × β)) : KrausFamily (ι → α) ((ι → β) × (ι → β)) :=
  ⟨(ManyBody.prodFamily Γ).Index, fun j ↦ ((ManyBody.prodFamily Γ).op j).submatrix
    (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ β) (fun _ ↦ β)).symm id⟩

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem map_symmExtPi (Γ : ι → KrausFamily α (β × β)) (ρ : Matrix (ι → α) (ι → α) ℂ) :
    (symmExtPi Γ).map ρ = ((ManyBody.prodFamily Γ).map ρ).submatrix
      (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ β) (fun _ ↦ β)).symm
      (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ β) (fun _ ↦ β)).symm := by
  ext y y'
  simp only [KrausFamily.map_apply, Matrix.sum_apply, submatrix_apply, Matrix.mul_apply,
    conjTranspose_apply, symmExtPi, id]

omit [Fintype α] [DecidableEq β] in
theorem isTP_symmExtPi {Γ : ι → KrausFamily α (β × β)} (hΓ : ∀ i, (Γ i).IsTP) :
    (symmExtPi Γ).IsTP := by
  have h := KrausFamily.isTP_iff_effect_eq_one.mp (KrausFamily.IsTP.prodFamily hΓ)
  rw [KrausFamily.isTP_iff_effect_eq_one, ← h, KrausFamily.effect, KrausFamily.effect]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (((ManyBody.prodFamily Γ).op j).submatrix
      (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ β) (fun _ ↦ β)).symm id)ᴴ *
    ((ManyBody.prodFamily Γ).op j).submatrix
      (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ β) (fun _ ↦ β)).symm id = _
  rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _
    (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ β) (fun _ ↦ β)).symm.bijective]
  rfl

omit [DecidableEq β] in
/-- **Symmetric extensions of products**: the product of symmetric extensions of `Nᵢ` is a
symmetric extension of `⨂ᵢ Nᵢ`. -/
theorem IsSymmExt.pi {Γ : ι → KrausFamily α (β × β)} {N : ι → KrausFamily α β}
    (h : ∀ i, IsSymmExt (Γ i) (N i)) : IsSymmExt (symmExtPi Γ) (ManyBody.prodFamily N) := by
  classical
  refine ⟨isTP_symmExtPi fun i ↦ (h i).isTP, fun ρ ↦ ?_, fun ρ ↦ ?_⟩
  · have := IndependentNoise.linearMap_ext_single (L := ptRightLM ∘ₗ (symmExtPi Γ).map)
      (L' := (ManyBody.prodFamily N).map) fun x x' ↦ by
        rw [LinearMap.comp_apply, ptRightLM_apply, map_symmExtPi, Matrix.single_eq_piKronecker,
          ManyBody.map_prodFamily_piKronecker, ManyBody.map_prodFamily_piKronecker]
        ext b b'
        simp only [partialTraceRight_apply, submatrix_apply, piKronecker_apply, ← (h _).left]
        exact (Fintype.prod_sum fun i (c : β) ↦
          (Γ i).map (Matrix.single (x i) (x' i) 1) (b i, c) (b' i, c)).symm
    exact congrArg (· ρ) this
  · have := IndependentNoise.linearMap_ext_single (L := ptLeftLM ∘ₗ (symmExtPi Γ).map)
      (L' := (ManyBody.prodFamily N).map) fun x x' ↦ by
        rw [LinearMap.comp_apply, ptLeftLM_apply, map_symmExtPi, Matrix.single_eq_piKronecker,
          ManyBody.map_prodFamily_piKronecker, ManyBody.map_prodFamily_piKronecker]
        ext b b'
        simp only [partialTraceLeft_apply, submatrix_apply, piKronecker_apply, ← (h _).right]
        exact (Fintype.prod_sum fun i (c : β) ↦
          (Γ i).map (Matrix.single (x i) (x' i) 1) (c, b i) (c, b' i)).symm
    exact congrArg (· ρ) this

end SymmExtPi

/-! ### The bound for one pattern -/

section Pattern

variable {b c d R : Type} [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d] [DecidableEq d] [Fintype R] [DecidableEq R]

omit [DecidableEq b] [DecidableEq c] [Fintype d] [DecidableEq d] in
/-- The tensor product of two channels depends only on their maps. -/
theorem map_prod_congr_left {K K' : KrausFamily b b} (h : ∀ ρ, K.map ρ = K'.map ρ)
    (N : KrausFamily c d) : (K.prod N).map = (K'.prod N).map :=
  Matrix.linearMap_ext_kronecker fun x y ↦ by
    rw [KrausFamily.map_prod, KrausFamily.map_prod, h]

omit [Fintype d] [DecidableEq c] [DecidableEq d] in
/-- The entries of `(id ⊗ N)(Z)`. -/
theorem map_idFamily_prod_apply (N : KrausFamily c d) (Z : Matrix (b × c) (b × c) ℂ)
    (b₁ b₁' : b) (y y' : d) :
    ((idFamily b).prod N).map Z (b₁, y) (b₁', y') =
      ∑ j, ∑ x, ∑ x', N.op j y x * Z (b₁, x) (b₁', x') * star (N.op j y' x') := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change ∑ i : Unit × N.Index, ((1 : Matrix b b ℂ) ⊗ₖ N.op i.2 * Z *
    ((1 : Matrix b b ℂ) ⊗ₖ N.op i.2)ᴴ) (b₁, y) (b₁', y') = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ Matrix.mul_apply,
    kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  exact Finset.sum_comm

/-- Moving the identity factor of `id ⊗ N` into the reference. -/
theorem reindex_blockExt_idFamily_prod (N : KrausFamily c d)
    (τ : Matrix ((b × c) × R) ((b × c) × R) ℂ) :
    reindexHom (prodRefEquiv b d R) (blockExt ((idFamily b).prod N).map R τ) =
      blockExt N.map (b × R) (reindexHom (prodRefEquiv b c R) τ) := by
  ext ⟨y, b₁, r⟩ ⟨y', b₁', r'⟩
  change blockExt ((idFamily b).prod N).map R τ ((b₁, y), r) ((b₁', y'), r') =
    blockExt N.map (b × R) (τ.submatrix (prodRefEquiv b c R).symm (prodRefEquiv b c R).symm)
      (y, b₁, r) (y', b₁', r')
  simp only [IndependentNoise.blockExt_apply, map_idFamily_prod_apply, KrausFamily.map_apply,
    Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, blk, of_apply, submatrix_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq b] [DecidableEq c] [DecidableEq R] in
/-- A state has a nonempty index type. -/
theorem nonempty_of_trace_eq_one {m : Type} [Fintype m] {τ : Matrix m m ℂ}
    (hτ1 : τ.trace = 1) : Nonempty m := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp [Matrix.trace] at hτ1

/-- **The coherent information of `K ⊗ N`, for `K` the identity and `N` with a symmetric
extension, is at most `log |b|`**: with `B₁` the output of `K` and `B₂` that of `N`,
`-S(R | B₁B₂) = S(B₁B₂) - S(RB₁B₂) ≤ S(B₁) + S(B₂) - S(RB₁B₂) ≤ S(B₁) ≤ log |b|`, where
`S(B₂) ≤ S(RB₁B₂)` is the nonpositivity of the coherent information of `N` with the reference
`RB₁` (`refCondEntropy_blockExt_nonneg`). -/
theorem neg_refCondEntropy_blockExt_prod_le {K : KrausFamily b b} (hKid : ∀ ρ, K.map ρ = ρ)
    {N : KrausFamily c d} (hN : N.IsTP) {Γ : KrausFamily c (d × d)} (hΓ : IsSymmExt Γ N)
    {τ : Matrix ((b × c) × R) ((b × c) × R) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    -refCondEntropy (blockExt (K.prod N).map R τ) ≤ Real.log (Fintype.card b) := by
  have hmap : (K.prod N).map = ((idFamily b).prod N).map :=
    map_prod_congr_left (fun ρ ↦ (hKid ρ).trans (map_idFamily ρ).symm) N
  rw [hmap]
  obtain ⟨⟨⟨b₀, c₀⟩, r₀⟩⟩ := nonempty_of_trace_eq_one hτ1
  have : Nonempty b := ⟨b₀⟩
  have : Nonempty c := ⟨c₀⟩
  have : Nonempty R := ⟨r₀⟩
  have : Nonempty d := hN.nonempty_target
  set ω := blockExt ((idFamily b).prod N).map R τ with hωdef
  obtain ⟨hω, hω1⟩ := blockExt_state (isTP_idFamily.prod hN) hτ hτ1
  have hR := ConditionalMovement.QuantumSSA.ptrR_posSemidef hω
  have hR1 : (ptrR ω).trace = 1 := by rw [trace_ptrR, hω1]
  have hsub := ConditionalMovement.QuantumSSA.entropy_subadditive hR
  rw [hR1, Complex.one_re, Real.negMulLog_one, add_zero] at hsub
  have hb := traceEntropy_le_log_card (ConditionalMovement.QuantumSSA.ptrR_posSemidef hR)
    (by rw [trace_ptrR, hR1])
  have had := refCondEntropy_blockExt_nonneg hΓ (X := b × R)
    (ConditionalMovement.QuantumSSA.reindexHom_posSemidef (prodRefEquiv b c R) hτ)
  rw [← reindex_blockExt_idFamily_prod, ← hωdef, refCondEntropy,
    ConditionalMovement.QuantumSSA.entropy_reindexHom _ hω.isHermitian] at had
  have hpt : ptrR (reindexHom (prodRefEquiv b d R) ω) = ptrL (ptrR ω) := by
    ext y y'
    simp only [ptrR, ptrL, Fintype.sum_prod_type]
    rfl
  rw [hpt] at had
  unfold refCondEntropy
  linarith

end Pattern

/-! ### Reindexing the channel output -/

section Reindex

variable {k k' l l' R : Type} [Fintype k] [Fintype k'] [Fintype l] [DecidableEq l] [Fintype l']
  [DecidableEq l'] [Fintype R] [DecidableEq R]

omit [Fintype k] [Fintype k'] [Fintype l] [DecidableEq l] [Fintype l'] [DecidableEq l']
  [Fintype R] [DecidableEq R] in
/-- `blockExt` of a channel conjugated by relabellings of its input and output. -/
theorem blockExt_of_reindex {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ}
    {Ψ : Matrix k' k' ℂ →ₗ[ℂ] Matrix l' l' ℂ} (e : k ≃ k') (f : l ≃ l')
    (h : ∀ σ, Φ σ = (Ψ (σ.submatrix e.symm e.symm)).submatrix f f)
    (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt Φ R Y = (blockExt Ψ R (Y.submatrix (e.symm.prodCongr (Equiv.refl R))
      (e.symm.prodCongr (Equiv.refl R)))).submatrix (f.prodCongr (Equiv.refl R))
        (f.prodCongr (Equiv.refl R)) := by
  ext ⟨u, r⟩ ⟨u', r'⟩
  simp only [IndependentNoise.blockExt_apply, submatrix_apply, h]
  rfl

/-- The conditional entropy `S(R | B)` does not depend on the labelling of `B`. -/
theorem refCondEntropy_submatrix (f : l ≃ l') {X : Matrix (l' × R) (l' × R) ℂ}
    (hX : X.PosSemidef) :
    refCondEntropy (X.submatrix (f.prodCongr (Equiv.refl R)) (f.prodCongr (Equiv.refl R))) =
      refCondEntropy X := by
  have h1 := traceEntropy_reindex (f.prodCongr (Equiv.refl R)).symm hX.isHermitian
  have h2 := traceEntropy_reindex f.symm
    (ConditionalMovement.QuantumSSA.ptrR_posSemidef hX).isHermitian
  have hp : ptrR (X.submatrix (f.prodCongr (Equiv.refl R)) (f.prodCongr (Equiv.refl R))) =
      reindex f.symm f.symm (ptrR X) := by
    ext u u'
    rfl
  rw [refCondEntropy, refCondEntropy, hp, h2, ← h1]
  rfl

end Reindex

/-! ### Erasure-like patterns of a mixture -/

section Patterns

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The **pattern channel**: `K` on the sites of `S` and `L` on the others. -/
def patternChannel (K L : KrausFamily α β) (S : Finset ι) : KrausFamily (ι → α) (ι → β) :=
  ManyBody.prodFamily fun i ↦ if i ∈ S then K else L

/-- The pattern bound for the sites satisfying a predicate `p` (see
`neg_refCondEntropy_blockExt_pattern_le`). -/
theorem neg_refCondEntropy_blockExt_pi_ite_le (p : ι → Prop) [DecidablePred p]
    {A : KrausFamily α α} (hA : A.IsTP) {Γ : KrausFamily α (α × α)} (hΓ : IsSymmExt Γ A)
    {R : Type} [Fintype R] [DecidableEq R] {ρ : Matrix ((ι → α) × R) ((ι → α) × R) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    -refCondEntropy (blockExt (ManyBody.prodFamily fun i ↦ if p i then idFamily α else A).map R ρ) ≤
      Fintype.card {i // p i} * Real.log (Fintype.card α) := by
  let F : ι → KrausFamily α α := fun i ↦ if p i then idFamily α else A
  let e := Equiv.piEquivPiSubtypeProd p fun _ : ι ↦ α
  have hsplit := fun σ ↦ map_pi_split (X := fun _ ↦ α) (Y := fun _ ↦ α) p F σ
  have hK : ∀ σ, (ManyBody.prodFamily fun i : {i // p i} ↦ F i).map σ = σ := by
    have : (ManyBody.prodFamily fun i : {i // p i} ↦ F i).map = LinearMap.id :=
      IndependentNoise.linearMap_ext_single fun x x' ↦ by
        rw [Matrix.single_eq_piKronecker, ManyBody.map_prodFamily_piKronecker, LinearMap.id_apply]
        congr 1
        funext i
        simp only [F, ite_eq_left i.property, map_idFamily]
    exact fun σ ↦ by rw [this, LinearMap.id_apply]
  have hN : (ManyBody.prodFamily fun i : {i // ¬p i} ↦ F i).IsTP := KrausFamily.IsTP.prodFamily
      fun i ↦ by
    simp only [F, ite_eq_right i.property]
    exact hA
  have hNΓ : IsSymmExt (symmExtPi fun _ : {i // ¬p i} ↦ Γ)
      (ManyBody.prodFamily fun i : {i // ¬p i} ↦ F i) :=
    IsSymmExt.pi fun i ↦ by
      simp only [F, ite_eq_right i.property]
      exact hΓ
  let τ := ρ.submatrix (e.symm.prodCongr (Equiv.refl R)) (e.symm.prodCongr (Equiv.refl R))
  have hτ : τ.PosSemidef := hρ.submatrix _
  have hτ1 : τ.trace = 1 := by
    rw [← hρ1]
    exact Matrix.trace_submatrix_equiv _ _
  rw [blockExt_of_reindex e e hsplit, refCondEntropy_submatrix e
    (IndependentNoise.posSemidef_blockExt _ hτ)]
  refine (neg_refCondEntropy_blockExt_prod_le hK hN hNΓ hτ hτ1).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

/-- **The coherent information of one pattern** of the identity and a channel `A` with a
symmetric extension is at most `|S| log d`: split the sites into `S` (the identity) and `Sᶜ`,
on which `A^{⊗Sᶜ}` has the symmetric extension `Γ^{⊗Sᶜ}`, and apply
`neg_refCondEntropy_blockExt_prod_le`. -/
theorem neg_refCondEntropy_blockExt_pattern_le {A : KrausFamily α α} (hA : A.IsTP)
    {Γ : KrausFamily α (α × α)} (hΓ : IsSymmExt Γ A) (S : Finset ι) {R : Type} [Fintype R]
    [DecidableEq R] {ρ : Matrix ((ι → α) × R) ((ι → α) × R) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    -refCondEntropy (blockExt (patternChannel (idFamily α) A S).map R ρ) ≤
      #S * Real.log (Fintype.card α) := by
  have h := neg_refCondEntropy_blockExt_pi_ite_le (· ∈ S) hA hΓ hρ hρ1
  rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  exact h

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- **The tensor power of a mixture is a mixture of patterns**:
`(t K + (1 - t) L)^{⊗n} = ∑_S t^{|S|} (1 - t)^{n - |S|} K^{⊗S} ⊗ L^{⊗Sᶜ}`. -/
theorem map_pi_mix2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (K L : KrausFamily α β) :
    (ManyBody.prodFamily fun _ : ι ↦ mix2 t K L).map =
      ∑ S : Finset ι, (erasureWeight t S : ℂ) • (patternChannel K L S).map := by
  classical
  refine IndependentNoise.linearMap_ext_single fun x x' ↦ ?_
  rw [Matrix.single_eq_piKronecker, ManyBody.map_prodFamily_piKronecker, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, patternChannel, ManyBody.map_prodFamily_piKronecker, map_mix2 ht0
      ht1]
  ext y y'
  simp only [piKronecker_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    erasureWeight]
  have hite : ∀ (S : Finset ι) (i : ι), (if i ∈ S then K else L).map
      (Matrix.single (x i) (x' i) 1) (y i) (y' i) =
      if i ∈ S then K.map (Matrix.single (x i) (x' i) 1) (y i) (y' i)
        else L.map (Matrix.single (x i) (x' i) 1) (y i) (y' i) := fun S i ↦ by
    split_ifs <;> rfl
  simp only [hite, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [← sum_prod_ite_mem]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

end Patterns

/-! ### Concavity of the conditional entropy -/

section Concavity

variable {m n κ : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype κ]

/-- `S(R | B)` is QICLean's `Entropy.conditionalEntropy` of the swapped matrix. -/
theorem refCondEntropy_eq_entropy_conditionalEntropy {X : Matrix (m × n) (m × n) ℂ}
    (hX : X.PosSemidef) :
    refCondEntropy X = Entropy.conditionalEntropy (reindexHom (Equiv.prodComm m n) X)
      (ConditionalMovement.QuantumSSA.reindexHom_posSemidef _ hX).isHermitian := by
  rw [Entropy.conditionalEntropy_eq_re_trace_cfc,
    refCondEntropy_eq_conditionalEntropy hX.isHermitian]
  rfl

/-- **Concavity of the conditional entropy** `S(R | B)`: for positive semidefinite `τ_j` and
weights `w_j ≥ 0`, `∑_j w_j S(R | B)_{τ_j} ≤ S(R | B)_{∑_j w_j τ_j}`. (QICLean's
`Entropy.sum_conditionalEntropy_le`, from strong subadditivity.) -/
theorem sum_mul_refCondEntropy_le (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (τ : κ → Matrix (m × n) (m × n) ℂ) (hτ : ∀ j, (τ j).PosSemidef) :
    ∑ j, w j * refCondEntropy (τ j) ≤ refCondEntropy (∑ j, (w j : ℂ) • τ j) := by
  set e := Equiv.prodComm m n
  have hA : ∀ j, (reindexHom e (w j • τ j)).PosSemidef := fun j ↦
    ConditionalMovement.QuantumSSA.reindexHom_posSemidef _ ((hτ j).smul (hw j))
  have h := Entropy.sum_conditionalEntropy_le (fun j ↦ reindexHom e (w j • τ j)) hA
  have hsum : (∑ j, (w j : ℂ) • τ j) = ∑ j, w j • τ j :=
    Finset.sum_congr rfl fun j _ ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have htot : (∑ j, w j • τ j).PosSemidef := posSemidef_sum _ fun j _ ↦ (hτ j).smul (hw j)
  rw [hsum, refCondEntropy_eq_entropy_conditionalEntropy htot]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) (h.trans_eq ?_)
  · have hj := ConditionalMovement.QuantumSSA.reindexHom_posSemidef e (hτ j)
    calc w j * refCondEntropy (τ j)
        = w j * Entropy.conditionalEntropy (reindexHom e (τ j)) hj.isHermitian := by
          rw [refCondEntropy_eq_entropy_conditionalEntropy (hτ j)]
      _ = Entropy.conditionalEntropy (w j • reindexHom e (τ j))
            (hj.smul (hw j)).isHermitian :=
          (Entropy.conditionalEntropy_real_smul (w j) _ _).symm
      _ = _ := Entropy.conditionalEntropy_congr
          (ConditionalMovement.QuantumSSA.reindexHom_smul_real e (w j) (τ j)).symm _ _
  · exact Entropy.conditionalEntropy_congr (map_sum (reindexHom e) _ _).symm _ _

end Concavity

/-! ### The converse for mixtures of the identity with an antidegradable channel -/

section Converse

/-- The expected number of sites of a random set containing each site with probability `t`:
`∑_S t^{|S|} (1 - t)^{n - |S|} |S| = t n`. -/
theorem sum_erasureWeight_mul_card {ι : Type} [Fintype ι] [DecidableEq ι] (t : ℝ) :
    ∑ S : Finset ι, erasureWeight t S * (#S : ℝ) = t * Fintype.card ι := by
  have h := sum_prod_mul_card_compl (ι := ι) ((1 - t) / 2)
  rw [show 2 * ((1 - t) / 2) = 1 - t by ring, show 1 - (1 - t) = t by ring] at h
  rw [← h]
  refine Fintype.sum_equiv (Equiv.mk Compl.compl Compl.compl compl_compl compl_compl) _ _ fun S ↦ ?_
  simp only [Equiv.coe_fn_mk, compl_compl, erasureWeight, Finset.mem_compl, ite_not]

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **The coherent information of `n` uses of `N = t id + (1 - t) A`**, with `A` a channel with
a symmetric extension, is at most `t n log d` for every input state and every reference:
expand `N^{⊗n}` over the patterns `S` of the identity (`map_pi_mix2`), use the concavity of the
conditional entropy (`sum_mul_refCondEntropy_le`) and the bound `|S| log d` for each pattern
(`neg_refCondEntropy_blockExt_pattern_le`), and average `|S|`. -/
theorem outCohInfo_tensorPow_le_of_mix {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {N A : KrausFamily α α} (hA : A.IsTP) {Γ : KrausFamily α (α × α)} (hΓ : IsSymmExt Γ A)
    (hmix : N.map = (mix2 t (idFamily α) A).map) (n : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    {ρ : Matrix ((Fin n → α) × R) ((Fin n → α) × R) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    outCohInfo (N.tensorPow n) ρ ≤ t * n * Real.log (Fintype.card α) := by
  have hmap : (N.tensorPow n).map =
      ∑ S : Finset (Fin n), (erasureWeight t S : ℂ) • (patternChannel (idFamily α) A S).map := by
    rw [KrausFamily.map_tensorPow_congr hmix]
    exact map_pi_mix2 ht0 ht1 _ _
  have hw : ∀ S : Finset (Fin n), 0 ≤ erasureWeight t S := fun S ↦
    Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith
  set τ : Finset (Fin n) → Matrix ((Fin n → α) × R) ((Fin n → α) × R) ℂ :=
    fun S ↦ blockExt (patternChannel (idFamily α) A S).map R ρ
  have hτ : ∀ S, (τ S).PosSemidef := fun S ↦ IndependentNoise.posSemidef_blockExt _ hρ
  have hsum : blockExt (N.tensorPow n).map R ρ = ∑ S, (erasureWeight t S : ℂ) • τ S := by
    rw [hmap, IndependentNoise.blockExt_sum_map]
    simp only [IndependentNoise.blockExt_smul_map, τ]
  have hc := sum_mul_refCondEntropy_le (fun S ↦ erasureWeight t S) hw τ hτ
  have hS : ∀ S, erasureWeight t S * -refCondEntropy (τ S) ≤
      erasureWeight t S * (#S * Real.log (Fintype.card α)) := fun S ↦
    mul_le_mul_of_nonneg_left (neg_refCondEntropy_blockExt_pattern_le hA hΓ S hρ hρ1) (hw S)
  have hsumS := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) ↦ hS S
  have hexp : ∑ S : Finset (Fin n), erasureWeight t S * (#S * Real.log (Fintype.card α)) =
      t * n * Real.log (Fintype.card α) := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, sum_erasureWeight_mul_card, Fintype.card_fin]
  rw [outCohInfo, hsum]
  simp only [mul_neg, Finset.sum_neg_distrib] at hsumS
  linarith

/-- **The one-shot coherent information of `n` uses of `t id + (1 - t) A`** is at most
`t n log d`. -/
theorem chanCohInfo_tensorPow_le_of_mix [Nonempty α] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {N A : KrausFamily α α} (hN : N.IsTP) (hA : A.IsTP) {Γ : KrausFamily α (α × α)}
    (hΓ : IsSymmExt Γ A) (hmix : N.map = (mix2 t (idFamily α) A).map) (n : ℕ) :
    chanCohInfo (N.tensorPow n) ≤ t * n * Real.log (Fintype.card α) :=
  csSup_le ⟨0, zero_mem_cohInfoValues (KrausFamily.isTP_tensorPow hN n)⟩ fun _ ⟨_, _, hρ, hρ1, h⟩ ↦
    h ▸ outCohInfo_tensorPow_le_of_mix ht0 ht1 hA hΓ hmix n hρ hρ1

/-- **The regularized coherent information of `t id + (1 - t) A`** is at most `t log d`. -/
theorem regCohInfo_le_of_mix [Nonempty α] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {N A : KrausFamily α α} (hN : N.IsTP) (hA : A.IsTP) {Γ : KrausFamily α (α × α)}
    (hΓ : IsSymmExt Γ A) (hmix : N.map = (mix2 t (idFamily α) A).map) :
    regCohInfo N ≤ t * Real.log (Fintype.card α) := by
  refine le_of_tendsto (tendsto_regCohInfo hN) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn']
  have := chanCohInfo_tensorPow_le_of_mix ht0 ht1 hN hA hΓ hmix n
  linarith

/-- **The quantum capacity of a mixture of the identity with an antidegradable channel**:
if `N = t id + (1 - t) A` and `A` has a symmetric extension, then `Q(N) ≤ t log₂ d`. This is the
bound `Q(t id + (1 - t) A) ≤ t Q(id) + (1 - t) Q(A)` for `Q(A) = 0`, proved through the
regularized coherent information (the flagged-channel argument, with the flag implicit in the
concavity of the conditional entropy). -/
theorem quantumCapacity_le_of_mix [Nonempty α] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {N A : KrausFamily α α} (hN : N.IsTP) (hA : A.IsTP) {Γ : KrausFamily α (α × α)}
    (hΓ : IsSymmExt Γ A) (hmix : N.map = (mix2 t (idFamily α) A).map) :
    quantumCapacity N ≤ t * Real.logb 2 (Fintype.card α) := by
  have h := quantumCapacity_le_regCohInfo hN
  have hr := regCohInfo_le_of_mix ht0 ht1 hN hA hΓ hmix
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, mul_div_assoc']
  exact h.trans (div_le_div_of_nonneg_right hr hlog2.le)

end Converse

/-! ### The depolarizing channel -/

section Depolarizing

/-- **`D_p` is a mixture of the identity and `D_{1/4}`**: `D_p = (1 - 4p) id + 4p D_{1/4}` for
`0 ≤ p ≤ 1/4`. -/
theorem map_depolarizingChannel_eq_mix2 {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 4) :
    (depolarizingChannel p).map =
      (mix2 (1 - 4 * p) (idFamily (ZMod 2)) (depolarizingChannel (1 / 4))).map := by
  refine LinearMap.ext fun ρ ↦ ?_
  rw [map_mix2 (by linarith) (by linarith), map_idFamily,
    map_depolarizingChannel' hp (by linarith),
    map_depolarizingChannel' (by norm_num) (by norm_num)]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **A sharper upper bound on the quantum capacity of the depolarizing channel**:
`Q(D_p) ≤ 1 - 4p` for `0 ≤ p ≤ 1/4`, since `D_p = (1 - 4p) id + 4p D_{1/4}` and `D_{1/4}` has a
symmetric extension (the universal cloner). This improves the degraded-erasure bound
`1 - 8p/3` (`quantumCapacity_depolarizingChannel_le_of_le_quarter`) for every `0 < p ≤ 1/4`. -/
theorem quantumCapacity_depolarizingChannel_le_one_sub_four_mul {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 4) : quantumCapacity (depolarizingChannel p) ≤ 1 - 4 * p := by
  have h := quantumCapacity_le_of_mix (by linarith) (by linarith)
    (isTP_depolarizingChannel hp (by linarith))
    (isTP_depolarizingChannel (by norm_num) (by norm_num)) isSymmExt_clonerExt
    (map_depolarizingChannel_eq_mix2 hp hp1)
  rwa [ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one] at h

/-- **Upper bounds on `Q(D_p)` over the whole range**: `Q(D_p) ≤ max(0, 1 - 4p)` for
`0 ≤ p ≤ 1`, combining `quantumCapacity_depolarizingChannel_le_one_sub_four_mul` with
`Q(D_p) = 0` for `p ≥ 1/4` (`quantumCapacity_depolarizingChannel_eq_zero`). -/
theorem quantumCapacity_depolarizingChannel_le_max {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    quantumCapacity (depolarizingChannel p) ≤ max 0 (1 - 4 * p) := by
  rcases le_total p (1 / 4) with h | h
  · exact (quantumCapacity_depolarizingChannel_le_one_sub_four_mul hp h).trans (le_max_right _ _)
  · rw [quantumCapacity_depolarizingChannel_eq_zero h hp1]
    exact le_max_left _ _

/-- The new bound is strictly below the degraded-erasure bound for `0 < p`. -/
theorem one_sub_four_mul_lt {p : ℝ} (hp : 0 < p) : 1 - 4 * p < 1 - 8 * p / 3 := by
  linarith

end Depolarizing

end Capacity
