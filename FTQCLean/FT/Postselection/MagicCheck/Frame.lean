/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.StabilizerSectors

/-!
# A weight-preserving Clifford check in the syndrome frame

A cultivation check measures a Hermitian Clifford involution `U` and keeps the outcome `+1`.
The accepted part is `C = (1 + U)/2`. For the `[[7,1,3]]` color code, `U = H_XY^{⊗7}`. This
file describes `C` in the decoded coordinates of a stabilizer code
(`StabCode.Frame.embed`), under four hypotheses (`CliffordCheck`):

* `U` conjugates every Pauli operator to a Pauli operator of the same weight;
* `U² = 1`;
* `U` is Hermitian;
* `U` preserves the code space.

The results:
* `CheckFrame.mulVec_mem`: `U` maps the syndrome space of `s` into that of
  `perm s = syndrome (σ (dec s))`.
* `CheckFrame.perm_perm`, `CheckFrame.jw_perm`: `perm` is an involution and, with a table of
  least weight, preserves the junk weight `jw`.
* `CheckFrame.checkDec_eq_zero`: in decoded coordinates `C` connects only `s` to `s` and to
  `perm s`. So it preserves the junk weight (`CheckFrame.jw_eq_of_checkDec_ne_zero`) and maps
  the code sector to itself (`CheckFrame.checkDec_zero_eq_zero`).
* `CheckFrame.codeBlock_mul_self`: on the code sector `C` is a Hermitian projector on the
  logical strings. For the magic-state check it is the projector onto the magic state.

This is item E3 of `docs/research/postselection/cultivation_coherent_circuit.md` (§9.2), in the form
used by the `[[7,1,3]]` instance. Only the action on junk weights and on the code sector is needed
there, because the good blocks of a round meet the check only in the code sector.
-/

open Matrix Module

namespace CheckFrame

open Pauli StabCode StabilizerSectors

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] {S : StabCode ι}

/-- **A weight-preserving Clifford check**: a Hermitian involution that conjugates Pauli
operators to Pauli operators of the same weight and preserves the code space. -/
structure CliffordCheck (S : StabCode ι) (U : Matrix (ι → F2) (ι → F2) ℂ) where
  /-- The conjugation action on Pauli operators, phases included. -/
  σ : Pauli ι → Pauli ι
  conj : ∀ P, U * toMatrix P = toMatrix (σ P) * U
  weight : ∀ P, (σ P).weight = P.weight
  sq : U * U = 1
  herm : Uᴴ = U
  code : ∀ ψ ∈ S.codeSpace, U *ᵥ ψ ∈ S.codeSpace

variable (F : S.Frame lam κ) {U : Matrix (ι → F2) (ι → F2) ℂ} (h : CliffordCheck S U)

theorem syndromeSpace_eq_map (s : κ → F2) :
    syndromeSpace F.gen s = S.codeSpace.map (toMatrix (F.dec s)).mulVecLin := by
  conv_lhs => rw [← F.syndrome_dec s]
  rw [F.isBasis.isGeneratedBy.syndromeSpace_syndrome, codeSpace_conj]

/-- The syndrome reached by the check from `s`. -/
noncomputable def perm (s : κ → F2) : κ → F2 := F.syndrome (h.σ (F.dec s))

/-- **The check maps the syndrome space of `s` into that of `perm s`.** -/
theorem mulVec_mem {s : κ → F2} {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace F.gen s) :
    U *ᵥ ψ ∈ syndromeSpace F.gen (perm F h s) := by
  rw [syndromeSpace_eq_map] at hψ
  obtain ⟨φ, hφ, rfl⟩ := Submodule.mem_map.1 hψ
  rw [mulVecLin_apply, mulVec_mulVec, h.conj, ← mulVec_mulVec]
  have h0 : U *ᵥ φ ∈ syndromeSpace F.gen 0 := by
    rw [F.isBasis.isGeneratedBy.syndromeSpace_zero]; exact h.code φ hφ
  have := toMatrix_mulVec_mem_syndromeSpace (h.σ (F.dec s)) h0
  rwa [zero_add] at this

omit [DecidableEq ι] in
theorem gen_isHermitian (i : κ) : (F.gen i).IsHermitian :=
  F.isBasis.isGeneratedBy.isHermitian i

/-- A nonzero vector lies in at most one syndrome space. -/
theorem eq_of_mem_of_mem {s s' : κ → F2} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ syndromeSpace F.gen s) (hψ' : ψ ∈ syndromeSpace F.gen s') (h0 : ψ ≠ 0) :
    s = s' := by
  by_contra hne
  have hd := (iSupIndep_syndromeSpace F.gen).pairwiseDisjoint hne
  exact h0 ((Submodule.disjoint_def.1 hd) ψ hψ hψ')

/-- **The check permutes the syndromes by an involution.** -/
theorem perm_perm (s : κ → F2) : perm F h (perm F h s) = s := by
  have hpos : 0 < finrank ℂ (syndromeSpace F.gen s) := by
    rw [F.isBasis.finrank_syndromeSpace]; positivity
  obtain ⟨ψ, hψ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hpos)
  have h2 := mulVec_mem F h (mulVec_mem F h hψ)
  rw [mulVec_mulVec, h.sq, one_mulVec] at h2
  exact (eq_of_mem_of_mem F hψ h2 h0).symm

/-- **The check preserves the junk weight** (with a table of least weight). -/
theorem jw_perm (hF : F.IsMinWeight) (s : κ → F2) : jw F (perm F h s) = jw F s := by
  have hle : ∀ t, jw F (perm F h t) ≤ jw F t := fun t => by
    have := hF (h.σ (F.dec t))
    rw [h.weight] at this
    exact this
  refine le_antisymm (hle s) ?_
  have := hle (perm F h s)
  rwa [perm_perm] at this

/-! ### The check in decoded coordinates -/

variable [DecidableEq lam]

variable (z : F.toLogicalFrame.ZeroState)

/-- The column of `embed` at `(x, s)`. -/
noncomputable def col (xs : (lam → F2) × (κ → F2)) : (ι → F2) → ℂ := fun c => F.embed z c xs

theorem col_mem (x : lam → F2) (s : κ → F2) : col F z (x, s) ∈ syndromeSpace F.gen s := by
  rw [syndromeSpace_eq_map]
  refine Submodule.mem_map.2 ⟨toMatrix (F.toHom (ofX x)) *ᵥ z.vec,
    toMatrix_mulVec_mem_codeSpace (F.toHom_mem_normalizer _) z.mem_codeSpace, ?_⟩
  funext c
  rfl

/-- **The accepted check** `C = (1 + U)/2` in decoded coordinates. -/
noncomputable def checkDec (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ :=
  (F.embed z)ᴴ * ((1 / 2 : ℂ) • (1 + U)) * F.embed z

theorem checkDec_apply (U : Matrix (ι → F2) (ι → F2) ℂ) (ys xs : (lam → F2) × (κ → F2)) :
    checkDec F z U ys xs = star (col F z ys) ⬝ᵥ (((1 / 2 : ℂ) • (1 + U)) *ᵥ col F z xs) := by
  rw [checkDec, Matrix.mul_assoc]
  rfl

/-- **The check connects `s` only to `s` and to `perm s`.** -/
theorem checkDec_eq_zero {x x' : lam → F2} {s s' : κ → F2} (h1 : s' ≠ s)
    (h2 : s' ≠ perm F h s) : checkDec F z U (x', s') (x, s) = 0 := by
  rw [checkDec_apply, Matrix.smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul,
    dotProduct_add, star_dotProduct_eq_zero_of_mem_syndromeSpace (gen_isHermitian F) h1
      (col_mem F z x' s') (col_mem F z x s),
    star_dotProduct_eq_zero_of_mem_syndromeSpace (gen_isHermitian F) h2
      (col_mem F z x' s') (mulVec_mem F h (col_mem F z x s)),
    add_zero, smul_zero]

include h in
/-- **The check preserves the junk weight in decoded coordinates.** -/
theorem jw_eq_of_checkDec_ne_zero (hF : F.IsMinWeight) {x x' : lam → F2} {s s' : κ → F2}
    (hne : checkDec F z U (x', s') (x, s) ≠ 0) : jw F s' = jw F s := by
  by_cases h1 : s' = s
  · rw [h1]
  by_cases h2 : s' = perm F h s
  · rw [h2, jw_perm F h hF]
  exact absurd (checkDec_eq_zero F h z h1 h2) hne

include h in
/-- **The check maps the code sector to itself.** -/
theorem checkDec_zero_eq_zero (hF : F.IsMinWeight) {x x' : lam → F2} {s' : κ → F2}
    (hs : s' ≠ 0) : checkDec F z U (x', s') (x, 0) = 0 := by
  by_contra hne
  have := jw_eq_of_checkDec_ne_zero F h z hF hne
  rw [jw_zero] at this
  exact hs (eq_zero_of_jw F this)

/-! ### The check on the code sector -/

/-- The check restricted to the code sector: a matrix on the logical strings. -/
noncomputable def codeBlock (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (lam → F2) (lam → F2) ℂ :=
  fun x' x => checkDec F z U (x', 0) (x, 0)

include h in
theorem check_mul_self : ((1 / 2 : ℂ) • (1 + U)) * ((1 / 2 : ℂ) • (1 + U)) =
    (1 / 2 : ℂ) • (1 + U) := by
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, h.sq, show (1 + U + (U + 1) : Matrix (ι → F2) (ι → F2) ℂ) = (2 : ℂ) • (1 + U)
      by rw [two_smul]; abel, smul_smul]
  norm_num

include h in
theorem checkDec_conjTranspose : (checkDec F z U)ᴴ = checkDec F z U := by
  simp only [checkDec, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
    conjTranspose_add, conjTranspose_one, h.herm, Matrix.mul_assoc]
  congr 2
  ext i j
  simp

variable [Fintype κ] [DecidableEq κ]

include h in
/-- **The decoded check is a projector.** -/
theorem checkDec_mul_self : checkDec F z U * checkDec F z U = checkDec F z U := by
  simp only [checkDec]
  rw [show (F.embed z)ᴴ * ((1 / 2 : ℂ) • (1 + U)) * F.embed z * ((F.embed z)ᴴ *
      ((1 / 2 : ℂ) • (1 + U)) * F.embed z) = (F.embed z)ᴴ * (((1 / 2 : ℂ) • (1 + U)) *
      (F.embed z * (F.embed z)ᴴ) * ((1 / 2 : ℂ) • (1 + U))) * F.embed z by
    simp only [Matrix.mul_assoc]]
  rw [F.embed_mul_conjTranspose, Matrix.mul_one, check_mul_self h]

omit [Fintype κ] [DecidableEq κ] in
include h in
/-- **The check on the code sector is a Hermitian projector.** -/
theorem codeBlock_mul_self [Finite κ] (hF : F.IsMinWeight) :
    codeBlock F z U * codeBlock F z U = codeBlock F z U ∧ (codeBlock F z U)ᴴ = codeBlock F z U := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨?_, ?_⟩
  · ext x' x
    have := congrFun (congrFun (checkDec_mul_self F h z) (x', 0)) (x, 0)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    rw [Matrix.mul_apply]
    change _ = checkDec F z U (x', 0) (x, 0)
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single (0 : κ → F2) fun t ht => by
      rw [checkDec_zero_eq_zero F h z hF ht, mul_zero]]
    rfl
  · ext x' x
    have := congrFun (congrFun (checkDec_conjTranspose F h z) (x', 0)) (x, 0)
    simpa [codeBlock, conjTranspose_apply] using this

end CheckFrame
