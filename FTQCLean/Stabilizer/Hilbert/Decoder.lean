/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Decomposition

/-!
# The filter and the ideal decoder of a stabilizer code

Two objects of the theory of fault tolerance are read off the decomposition of the physical
space by logical state and syndrome.

The *`r`-filter* is the projector onto the space of the code states with at most `r` errors.
In logical and syndrome coordinates it is the identity on the logical qubits tensored with the
diagonal projector `syndromeFilter` onto the syndromes of the Pauli operators of weight at most
`r`.

The *ideal decoder* measures the syndrome `s`, undoes the coset representative `dec s` and
undoes the encoder. Its Kraus operators are the blocks of rows of the adjoint of the unitary
`embed`. Applied after a Pauli error `E` on an encoded state it returns the state acted on by
the logical Pauli operator `logicalAction E 0`, which is a phase when the table is of least
weight and the error is within the correction radius of the code.

What is constructed from which choice: the space `errorSpace` and its projector from the
stabilizer alone; `syndromeFilter` from the generators; the ideal decoder from the frame and
the encoded zero state. The filter and the decoder refer to the same table `dec` exactly when
the table is of least weight (`syndromeFilter_eq_of_isMinWeight`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.4 (pp. 52-55) and Section 10.2.1 (Definition 10.7, the `r`-filter, and
Definition 10.8, the ideal decoder), pp. 166-167.

## Main definitions

* `Pauli.syndromeFilter`: the projector onto the syndromes of the errors of weight at most `r`.
* `StabCode.errorSpace`: the code states with at most `r` errors.
* `StabCode.Frame.decodeKraus`: the Kraus operators of the ideal decoder.

## Main statements

* `StabCode.IsGeneratedBy.errorSpace_eq`: the code states with at most `r` errors are a sum of
  syndrome spaces.
* `StabCode.Frame.projMatrix_errorSpace`: the filter is `1 ⊗ syndromeFilter` in logical and
  syndrome coordinates.
* `StabCode.Frame.sum_conjTranspose_decodeKraus_mul_self`: the ideal decoder is trace
  preserving.
* `StabCode.Frame.decodeKraus_mul_toMatrix_mul_encoderMatrix`: the ideal decoder after an
  error returns the logical action of the error.
-/

open Matrix Module
open scoped Kronecker

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- The diagonal projector, on the space of syndromes of the family `M`, onto the syndromes of
the Pauli operators of weight at most `r` (the `r`-filter of Gottesman, Definition 10.7,
p. 166, in syndrome coordinates). -/
noncomputable def syndromeFilter (M : κ → Pauli ι) (r : ℕ) : Matrix (κ → F2) (κ → F2) ℂ :=
  Matrix.diagonal fun s => if ∃ E : Pauli ι, E.weight ≤ r ∧ syndrome M E = s then 1 else 0

end Pauli

namespace StabCode

open Pauli

section ErrorSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- The space of the code states with at most `r` errors: the span of the states `E ψ` with `ψ`
in the code space and `E` a Pauli operator of weight at most `r` (Gottesman, Definition 10.7,
p. 166, the range of the `r`-filter). -/
def errorSpace (S : StabCode ι) (r : ℕ) : QCode (ι → F2) :=
  Submodule.span ℂ {φ | ∃ E : Pauli ι, E.weight ≤ r ∧ ∃ ψ ∈ S.codeSpace, φ = toMatrix E *ᵥ ψ}

theorem toMatrix_mulVec_mem_errorSpace {E : Pauli ι} {r : ℕ} (hE : E.weight ≤ r)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) : toMatrix E *ᵥ ψ ∈ S.errorSpace r :=
  Submodule.subset_span ⟨E, hE, ψ, hψ, rfl⟩

theorem errorSpace_mono (S : StabCode ι) {r r' : ℕ} (h : r ≤ r') :
    S.errorSpace r ≤ S.errorSpace r' :=
  Submodule.span_mono fun _ ⟨E, hE, ψ, hψ, hφ⟩ => ⟨E, hE.trans h, ψ, hψ, hφ⟩

/-- The code states with at most `r` errors are the sum of the syndrome spaces of the syndromes
of the Pauli operators of weight at most `r` (Gottesman, Definition 10.7, p. 166). -/
theorem IsGeneratedBy.errorSpace_eq {M : κ → Pauli ι} (h : S.IsGeneratedBy M) (r : ℕ) :
    S.errorSpace r =
      ⨆ s ∈ {s : κ → F2 | ∃ E : Pauli ι, E.weight ≤ r ∧ syndrome M E = s}, syndromeSpace M s := by
  refine le_antisymm ?_ ?_
  · rw [errorSpace, Submodule.span_le]
    rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    have hmem : toMatrix E *ᵥ ψ ∈ syndromeSpace M (syndrome M E) := by
      rw [← zero_add (syndrome M E)]
      exact toMatrix_mulVec_mem_syndromeSpace E (h.syndromeSpace_zero.symm ▸ hψ)
    exact Submodule.mem_iSup_of_mem (syndrome M E) (Submodule.mem_iSup_of_mem ⟨E, hE, rfl⟩ hmem)
  · refine iSup₂_le fun s ⟨E, hE, hs⟩ => ?_
    rw [← hs, ← zero_add (syndrome M E), ← map_syndromeSpace, h.syndromeSpace_zero,
      Submodule.map_le_iff_le_comap]
    intro ψ hψ
    exact toMatrix_mulVec_mem_errorSpace hE hψ

end ErrorSpace

namespace Frame

/-- For a correction table of least weight the filter selects the syndromes whose coset
representative has weight at most `r`: the filter and the ideal decoder are built from the same
table. -/
theorem syndromeFilter_eq_of_isMinWeight {ι lam κ : Type*} [Fintype ι] [Fintype lam]
    [Fintype κ] {S : StabCode ι} (F : S.Frame lam κ) (h : F.IsMinWeight) (r : ℕ) :
    syndromeFilter F.gen r =
      Matrix.diagonal fun s => if (F.dec s).weight ≤ r then (1 : ℂ) else 0 := by
  classical
  unfold syndromeFilter
  congr 1
  funext s
  exact if_congr (F.weight_dec_le_iff h (s := s) (r := r)).symm rfl rfl

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- The Kraus operators of the ideal decoder: on the syndrome `s`, undo the coset
representative `dec s` and then the encoder (Gottesman, Definition 10.8, p. 167). -/
noncomputable def decodeKraus (s : κ → F2) : Matrix (lam → F2) (ι → F2) ℂ :=
  (F.encoderMatrix z)ᴴ * toMatrix (F.dec s)⁻¹

/-- The Kraus operators of the ideal decoder are the blocks of rows of the adjoint of `embed`:
the ideal decoder is the change to logical and syndrome coordinates followed by the measurement
of the syndrome coordinate (Gottesman, Definition 10.8, p. 167). -/
theorem decodeKraus_eq_submatrix (s : κ → F2) :
    F.decodeKraus z s = ((F.embed z)ᴴ).submatrix (fun x : lam → F2 => (x, s)) id := by
  have hsub : (F.embed z).submatrix id (fun x : lam → F2 => (x, s)) =
      toMatrix (F.dec s) * F.encoderMatrix z := by
    ext c x
    rfl
  rw [decodeKraus, ← conjTranspose_toMatrix, ← Matrix.conjTranspose_mul, ← hsub]
  rfl

variable [Fintype κ]

/-- The ideal decoder applied after the Pauli error `E` on an encoded state observes the
syndrome of `E` and returns the state acted on by the logical operator `logicalAction E 0`
(Gottesman, Section 3.4.3, p. 55). With `Frame.logicalAction_toSymp_eq_zero` this is the
correction of the errors of weight at most `t` by a code of distance at least `2 t + 1`. -/
theorem decodeKraus_mul_toMatrix_mul_encoderMatrix (E : Pauli ι) (s : κ → F2) :
    F.decodeKraus z s * toMatrix E * F.encoderMatrix z =
      if s = F.syndrome E then toMatrix (F.logicalAction E 0) else 0 := by
  ext y x
  have h1 : (F.decodeKraus z s * toMatrix E * F.encoderMatrix z) y x =
      ((F.embed z)ᴴ * toMatrix E * F.embed z) (y, s) (x, 0) := by
    rw [decodeKraus_eq_submatrix, ← embed_submatrix_zero]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [h1, F.conjTranspose_embed_mul_toMatrix_mul_embed z E, decodedMatrix_apply, zero_add]
  split_ifs <;> rfl

variable [DecidableEq κ]

/-- The ideal decoder is trace preserving (Gottesman, Definition 10.8, p. 167). -/
theorem sum_conjTranspose_decodeKraus_mul_self :
    ∑ s, (F.decodeKraus z s)ᴴ * F.decodeKraus z s = 1 := by
  rw [← F.embed_mul_conjTranspose z]
  ext c d
  simp only [Matrix.sum_apply, Matrix.mul_apply, decodeKraus_eq_submatrix,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, star_star]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- In logical and syndrome coordinates the projector onto the code states with at most `r`
errors is the identity on the logical qubits tensored with the filter on the syndromes
(Gottesman, Definition 10.7, p. 166). -/
theorem projMatrix_errorSpace (r : ℕ) :
    (S.errorSpace r).projMatrix =
      F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ syndromeFilter F.gen r) *
        (F.embed z)ᴴ := by
  classical
  let p : (κ → F2) → Prop := fun s => ∃ E : Pauli ι, E.weight ≤ r ∧ F.syndrome E = s
  let D : Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ :=
    (1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ syndromeFilter F.gen r
  let P : Matrix (ι → F2) (ι → F2) ℂ := F.embed z * D * (F.embed z)ᴴ
  change (S.errorSpace r).projMatrix = P
  have hD : D =
      Matrix.diagonal fun xs : (lam → F2) × (κ → F2) => if p xs.2 then (1 : ℂ) else 0 := by
    ext ⟨y, t⟩ ⟨x, s⟩
    simp only [D, syndromeFilter, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.mk.injEq, p, Frame.syndrome]
    split_ifs <;> simp_all
  have hP_herm : P.IsHermitian := by
    have hD_herm : D.IsHermitian := by
      rw [hD, Matrix.IsHermitian]
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    dsimp only [P]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_herm.eq, ← Matrix.mul_assoc]
  have hcol : ∀ (x : lam → F2) (s : κ → F2),
      F.embed z *ᵥ Pi.single (x, s) 1 ∈ syndromeSpace F.gen s := by
    intro x s
    have heq : F.embed z *ᵥ Pi.single (x, s) 1 =
        toMatrix (F.dec s) *ᵥ (toMatrix (F.toHom (ofX x)) *ᵥ z.vec) := by
      funext c
      simp [embed_apply]
    rw [heq]
    have hmem : toMatrix (F.toHom (ofX x)) *ᵥ z.vec ∈ syndromeSpace F.gen 0 := by
      rw [F.isBasis.isGeneratedBy.syndromeSpace_zero]
      exact toMatrix_mulVec_mem_codeSpace (F.toHom_mem_normalizer (ofX x)) z.mem_codeSpace
    have hmem' := toMatrix_mulVec_mem_syndromeSpace (F.dec s) hmem
    rwa [zero_add, F.syndrome_dec] at hmem'
  have hP_mem : ∀ ψ, P *ᵥ ψ ∈ S.errorSpace r := by
    intro ψ
    have hexpand : ∀ w : (lam → F2) × (κ → F2) → ℂ,
        F.embed z *ᵥ w = ∑ xs, w xs • (F.embed z *ᵥ Pi.single xs 1) := by
      intro w
      funext c
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    dsimp only [P]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hexpand]
    refine Submodule.sum_mem _ fun xs _ => ?_
    have hval : (D *ᵥ ((F.embed z)ᴴ *ᵥ ψ)) xs =
        (if p xs.2 then (1 : ℂ) else 0) * ((F.embed z)ᴴ *ᵥ ψ) xs := by
      rw [hD, Matrix.mulVec_diagonal]
    rw [hval]
    split_ifs with hp
    · rw [one_mul]
      refine Submodule.smul_mem _ _ ?_
      rw [F.isBasis.isGeneratedBy.errorSpace_eq r]
      exact Submodule.mem_iSup_of_mem xs.2 (Submodule.mem_iSup_of_mem hp (hcol xs.1 xs.2))
    · rw [zero_mul, zero_smul]
      exact Submodule.zero_mem _
  have hP_fix : ∀ ψ ∈ S.errorSpace r, P *ᵥ ψ = ψ := by
    have hle : S.errorSpace r ≤ LinearMap.eqLocus P.mulVecLin LinearMap.id := by
      rw [F.isBasis.isGeneratedBy.errorSpace_eq r]
      refine iSup₂_le fun s hs ψ hψ => ?_
      change P *ᵥ ψ = ψ
      have hDv : D *ᵥ ((F.embed z)ᴴ *ᵥ ψ) = (F.embed z)ᴴ *ᵥ ψ := by
        funext ⟨x, t⟩
        rw [hD, Matrix.mulVec_diagonal]
        by_cases hts : t = s
        · subst hts
          have hpt : p t := hs
          simp [hpt]
        · have hzero : ((F.embed z)ᴴ *ᵥ ψ) (x, t) = 0 := by
            have hdot : ((F.embed z)ᴴ *ᵥ ψ) (x, t) =
                star (F.embed z *ᵥ Pi.single (x, t) 1) ⬝ᵥ ψ := by
              rw [← Matrix.star_dotProduct_conjTranspose_mulVec_eq, ← Pi.single_star, star_one,
                single_one_dotProduct]
            rw [hdot]
            exact star_dotProduct_eq_zero_of_mem_syndromeSpace
              F.isBasis.isGeneratedBy.isHermitian hts (hcol x t) hψ
          rw [hzero, mul_zero]
      dsimp only [P]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_mulVec,
        F.embed_mul_conjTranspose z, Matrix.one_mulVec]
    exact fun ψ hψ => hle hψ
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  simp only [Matrix.mulVecLin_apply]
  refine eq_of_forall_star_dotProduct_eq ((S.errorSpace r).projMatrix_mulVec_mem φ) (hP_mem φ)
    fun ψ hψ => ?_
  rw [(S.errorSpace r).star_dotProduct_projMatrix_mulVec hψ, Matrix.star_dotProduct_mulVec,
    hP_herm.eq, hP_fix ψ hψ]

end Frame

end StabCode
