/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryRectsMeas

/-!
# Measurement and preparation rectangles of the Steane compilation: the block algebra

The good rectangles of the preparation and measurement locations of the compiler of
`FTQCLean.FT.ExRec.HilbertMemoryCompile` are not transversal gadgets: a measurement segment is
seven column measurements (or resets), the verified preparation of `|0̄⟩` and the transversal
`X̄^o` for the decoded outcome `o`; a preparation segment is the verified preparation, whose first
seven locations reset the data qubits. This file proves the algebra of their decoded rectangles;
`FTQCLean.FT.ExRec.HilbertMemoryMPRects` applies it in situ.

## Main results

* `plD`, `exists_plD_of_isBlockLocal`, `rankOne_of_isBlockLocal` (**the rank-one lemma**): an
  operator acting on one block of a decoded register, projected on the logical value `0` on the
  left and `o` on the right, is `|0⟩⟨o|` on the block times an operator on the syndromes.
* `rp_sCodeF` (`rp_sCode` with the logical qubit as `F2`), `isGab_had` (the fault-free
  transversal Hadamard, Proposition 11.1), `isGab_one_sCodeF`.
* `prep_mulVec_of_mem_sxV1`, `prep_mulVec_of_mem_span`, `prepProj_mul_of_sxV1`,
  `prepProj_mul_of_span` (**the decoded output of the verified preparation**): a single-qubit
  error on `|0̄⟩` decodes to the logical `|0⟩` with a syndrome passing the `1`-filter (the
  Hamming decoding of every word near the simplex code is `0`, `Stab.embed_apply_eq_zero`; the
  single-qubit errors on the code space lie in `errorSpace 1`, `projMatrix_errorSpace`), and
  `|0̄⟩` itself to `|0⟩` with the trivial syndrome.
* `envE`, `Wd_rawOp`, `Wd_conjT_plD_envE`: an operator on the seven data qubits of a block
  (`rawOp`) in the decoded coordinates of the compiled circuit (`Wd`, the code `cB` with the
  workspaces and environments).
* `rp_decoded`, `prep_decoded`, `twist_decoded`: the input projection of the column
  measurements, the output projection of the verified preparation and the fault-free transversal
  gates, in decoded coordinates.
* `core_meas`, `core_prep` (**the composition of the measurement and preparation gadgets**): on
  the inputs passing the leading-EC filters, the measurement gadget acts as `|o⟩⟨o| t` (`t = 1`
  for `Z`, `t = H` for `X`) and the preparation gadget as `|0⟩⟨x|`, times syndrome operators,
  their outputs passing the filter of their faults.

## Restrictions

`t = 1`; the Steane code `DepthOne.sCode` of the compilation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.3 (transversal measurements), Section 13.1 (verified preparation),
Proposition 11.1, Definitions 10.7, 10.10, 10.11, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh AdaptiveCM

/-! ### Operators on one block of a decoded register -/

section Place

variable {B Lb Rb : Type} [Fintype B] [DecidableEq B] [DecidableEq Lb] [DecidableEq Rb]

/-- **An operator on the logical and syndrome registers of the block `b`** of a decoded register
`(B → Lb) × (B → Rb)`, the identity on the other blocks. -/
def plD (b : B) (Z : Matrix (Lb × Rb) (Lb × Rb) ℂ) :
    Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ :=
  (place1 b Z).submatrix (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm

theorem plD_mul [Fintype Lb] [Fintype Rb] (b : B) (Z Z' : Matrix (Lb × Rb) (Lb × Rb) ℂ) :
    plD b Z * plD b Z' = plD b (Z * Z') := by
  rw [plD, plD, plD, submatrix_mul_equiv, place1_mul]

theorem plD_kron (b : B) (U : Matrix Lb Lb ℂ) (A : Matrix Rb Rb ℂ) :
    plD b (U ⊗ₖ A) = place1 b U ⊗ₖ place1 b A := by
  rw [plD, place1, place1, place1, ← piKron_kronecker_submatrix]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

theorem place1_kron_one (b : B) (U : Matrix Lb Lb ℂ) :
    place1 b U ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ) = plD b (U ⊗ₖ (1 : Matrix Rb Rb ℂ)) := by
  rw [plD_kron, place1_one]

theorem one_kron_place1 (b : B) (A : Matrix Rb Rb ℂ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ place1 b A =
      plD b ((1 : Matrix Lb Lb ℂ) ⊗ₖ A) := by
  rw [plD_kron, place1_one]

theorem gFilt_single {Y : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [Fintype Rb]
    (Qc : BlockCode Y Lb Rb) (b : B) (r : B → ℕ) :
    Qc.gFilt {b} r = place1 b (Qc.filt (r b)) := by
  rw [gFilt, place1, update_one_eq_ite]
  congr 1
  funext c
  split_ifs with hc
  · rw [mem_singleton.1 hc]
  · rfl

/-- **An operator acting on one block of a decoded register is an operator on that block.** -/
theorem exists_plD_of_isBlockLocal {b : B}
    {Y : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ} (hY : IsBlockLocal Y {b}) :
    ∃ Z : Matrix (Lb × Rb) (Lb × Rb) ℂ, Y = plD b Z := by
  by_cases hne : Nonempty (Lb × Rb)
  · obtain ⟨g⟩ := hne
    refine ⟨CompiledEC.res b (fun _ => g) (regroupOp Y), ?_⟩
    rw [plD, ← CompiledEC.eq_place1_res hY]
    ext x y
    simp [regroupOp]
  · exact ⟨0, by
      ext ⟨x, s⟩
      exact absurd ⟨(x b, s b)⟩ hne⟩

end Place

/-! ### Rank-one operators on a qubit -/

section RankOne

variable {R : Type} [DecidableEq R]

theorem projF2_kron_one (a : F2) :
    projF2 a ⊗ₖ (1 : Matrix R R ℂ) = diagonal fun p : F2 × R => if p.1 = a then 1 else 0 := by
  ext ⟨x, s⟩ ⟨y, s'⟩
  simp only [projF2, kroneckerMap_apply, diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hx : x = y <;> by_cases hs : s = s' <;> simp [hx, hs]

/-- **A rank-one projection on both sides of an operator on a qubit and a register**:
`(|0⟩⟨0| ⊗ 1) Z (|o⟩⟨o| ⊗ 1) = |0⟩⟨o| ⊗ B`. -/
theorem projF2_mul_mul_projF2 [Fintype R] (o : F2) (Z : Matrix (F2 × R) (F2 × R) ℂ) :
    (projF2 0 ⊗ₖ (1 : Matrix R R ℂ)) * Z * (projF2 o ⊗ₖ (1 : Matrix R R ℂ)) =
      ket0bra o ⊗ₖ Matrix.of fun s s' => Z (0, s) (o, s') := by
  rw [projF2_kron_one, projF2_kron_one]
  ext ⟨x, s⟩ ⟨y, s'⟩
  simp only [diagonal_mul, mul_diagonal, kroneckerMap_apply, ket0bra, Matrix.of_apply]
  by_cases hx : x = 0 <;> by_cases hy : y = o
  · subst hx hy
    simp
  · simp [hy]
  · simp [hx]
  · simp [hx]

theorem pauliM_mul_ket0bra (o : F2) : pauliM o 0 * ket0bra o = hZ o := by
  ext a b
  simp only [Matrix.mul_apply, pauliM, ket0bra, hZ, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases o with rfl | rfl <;> simp

theorem ket0bra_mul_projF2 (x : F2) : ket0bra x * projF2 x = ket0bra x := by
  ext a b
  simp only [Matrix.mul_apply, ket0bra, projF2, Matrix.of_apply, diagonal_apply]
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases x with rfl | rfl <;> simp

theorem projF2_mul_self (a : F2) : projF2 a * projF2 a = projF2 a := by
  rw [projF2, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The rank-one lemma on one block**: an operator on the block `b` of a decoded register,
projected on the logical value `0` on the left and `o` on the right, is `|0⟩⟨o|` on `b` times an
operator on the syndromes. -/
theorem rankOne_of_isBlockLocal [Fintype R] {b : B} (o : F2)
    {Y : Matrix ((B → F2) × (B → R)) ((B → F2) × (B → R)) ℂ} (hY : IsBlockLocal Y {b}) :
    ∃ A : Matrix (B → R) (B → R) ℂ,
      (place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → R) (B → R) ℂ)) * Y *
        (place1 b (projF2 o) ⊗ₖ (1 : Matrix (B → R) (B → R) ℂ)) = place1 b (ket0bra o) ⊗ₖ A := by
  obtain ⟨Z, rfl⟩ := exists_plD_of_isBlockLocal hY
  refine ⟨place1 b (Matrix.of fun s s' => Z (0, s) (o, s')), ?_⟩
  rw [place1_kron_one, place1_kron_one, plD_mul, plD_mul, projF2_mul_mul_projF2, plD_kron]

end RankOne

/-! ### One Steane block with the logical qubit as `F2` -/

section Steane

open Steane713 Hamming743

/-- The regrouping of the decoded register of one block of `DepthOne.sCode` as that of
`sCodeF`. -/
abbrev eFS : F2 × (κS → F2) ≃ (Fin 1 → F2) × (κS → F2) :=
  Equiv.prodCongr eF (Equiv.refl _)

theorem sCodeF_conj (N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    sCodeF.D * N * sCodeF.Dᴴ = (DepthOne.sCode.D * N * DepthOne.sCode.Dᴴ).submatrix eFS eFS := by
  ext a b
  exact mul_mul_conjTranspose_submatrix _ _ _ a b

theorem one_kron_sCodeF_filt (r : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt r =
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt r).submatrix eFS eFS := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Matrix.one_apply, eF.injective.eq_iff]
  rfl

theorem kron_submatrix_eFS (U : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)
    (A : Matrix (κS → F2) (κS → F2) ℂ) :
    (U ⊗ₖ A).submatrix eFS eFS = U.submatrix eF eF ⊗ₖ A := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rfl

theorem projL_submatrix_eF (o : F2) : (projL o).submatrix eF eF = projF2 o := by
  ext a b
  simp only [submatrix_apply, projL, projF2, diagonal_apply, eF.injective.eq_iff]
  rfl

/-- **The logical input of a measurement or reset of a Steane block** (`rp_sCode`), with the
logical qubit as `F2`. -/
theorem rp_sCodeF {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2} {Fs : Finset (Fin 7)} {r : ℕ}
    (hr : r + Fs.card ≤ 1) (hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i) :
    sCodeF.D * piKronecker W * sCodeF.Dᴴ * ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt r) =
      sCodeF.D * piKronecker W * sCodeF.Dᴴ * ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt r) *
        (projF2 (decodeBit w) ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) := by
  rw [sCodeF_conj, one_kron_sCodeF_filt, submatrix_mul_equiv, ← projL_submatrix_eF,
    ← kron_submatrix_eFS, submatrix_mul_equiv, ← rp_sCode hr hW]

/-- **The one-block properties transported to the logical qubit as `F2`.** -/
theorem isGab_sCodeF {t : ℕ} {U : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    {N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ} (h : DepthOne.sCode.IsGab t U N s) :
    sCodeF.IsGab t (U.submatrix eF eF) N s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [sCodeF_conj, one_kron_sCodeF_filt, one_kron_sCodeF_filt, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_mul_equiv, h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨A, ?_⟩
    rw [sCodeF_conj, one_kron_sCodeF_filt, submatrix_mul_equiv, hA, kron_submatrix_eFS]

/-- **The transversal Hadamard of a Steane block**, fault-free: the GPP and GCP for the logical
Hadamard (Proposition 11.1). -/
theorem isGab_had : sCodeF.IsGab 1 hadM (piKronecker fun _ : Fin 7 => hadM) 0 := by
  have hu : ∀ _ : Fin 7, hadM ∈ Matrix.unitaryGroup F2 ℂ := fun _ =>
    Matrix.mem_unitaryGroup_iff'.2 hadM_unitary
  have h := Gadget.transversal1_isGa (t := 1) DepthOne.sZero DepthOne.sFrame_isMinWeight
    (by simpa using Steane713.distGE_code) hu hU_hadM
  have h2 := isGab_sCodeF (Stab.isGab_of_isGa h)
  rw [hadamard_submatrix_eF] at h2
  exact h2

/-- The fault-free identity of a Steane block. -/
theorem isGab_one_sCodeF : sCodeF.IsGab 1 1 (piKronecker fun _ : Fin 7 =>
    (1 : Matrix F2 F2 ℂ)) 0 := by
  rw [piKronecker_one]
  refine ⟨fun r _ => ?_, fun r _ => ⟨sCodeF.filt r, ?_⟩⟩
  · rw [Matrix.mul_one, sCodeF.D_unitary, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul,
      add_zero, sCodeF.filt_mul_self, Matrix.one_mul]
  · rw [Matrix.mul_one, sCodeF.D_unitary, Matrix.one_mul]

/-! #### The decoded output of the verified preparation -/

theorem sxInd_mem_codeSpace : sxInd ∈ Steane713.code.codeSpace := by
  have h := Gadget.steaneZeroState_mem_codeSpace css
  have he : Gadget.steaneZeroState css = sxInd := by
    funext y
    simp only [Gadget.steaneZeroState, CSSCode.cosetState, sxInd]
    rw [sub_zero]
    by_cases hy : IsSx y
    · rw [ite_eq_left ((isSx_iff_mem y).1 hy), ite_eq_left hy]
    · rw [ite_eq_right fun h' => hy ((isSx_iff_mem y).2 h'), ite_eq_right hy]
  rw [he] at h
  exact h

theorem codeSpace_le_errorSpace_zero : Steane713.code.codeSpace ≤ Steane713.code.errorSpace 0 :=
  fun ψ hψ => by
    have h := StabCode.toMatrix_mulVec_mem_errorSpace (S := Steane713.code) (E := 1)
      (r := 0) (by simp) hψ
    simpa using h

theorem actQ_eq_mulVec (q : Fin 7) (e : Matrix F2 F2 ℂ) (φ : (Fin 7 → F2) → ℂ) :
    actQ q e φ = place1 q e *ᵥ φ := by
  funext d
  have h := congrFun (congrFun (onQ7_mul_colOp q e φ 0) d) 0
  simp only [colOp, Matrix.mul_apply, Matrix.of_apply, ite_true] at h
  rw [← h]
  rfl

theorem actQ_mem_errorSpace (q : Fin 7) (e : Matrix F2 F2 ℂ) :
    actQ q e sxInd ∈ Steane713.code.errorSpace 1 := by
  rw [actQ_eq_mulVec]
  have hA : place1 q e ∈ ManyBody.weightAtMostOperators (fun _ : Fin 7 => F2) 1 :=
    (isSupportedOn_place1 q e).mem_weightAtMostOperators (by simp)
  simpa using Gadget.siteErrors_mulVec_mem_errorSpace_add hA
    (codeSpace_le_errorSpace_zero sxInd_mem_codeSpace)

theorem sxV1_le_errorSpace : sxV1 ≤ Steane713.code.errorSpace 1 := by
  rw [sxV1, Submodule.span_le]
  rintro _ ⟨⟨q, e⟩, rfl⟩
  exact actQ_mem_errorSpace q e

theorem span_sxInd_le_errorSpace :
    Submodule.span ℂ {sxInd} ≤ Steane713.code.errorSpace 0 := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact codeSpace_le_errorSpace_zero sxInd_mem_codeSpace

set_option maxRecDepth 100000 in
theorem simplex_parity : ∀ c : Fin 3 → F2,
    checkMatrix *ᵥ (c ᵥ* checkMatrix) = 0 ∧ parity (c ᵥ* checkMatrix) = 0 := by
  decide

theorem decodeBit_of_actQ {q : Fin 7} {e : Matrix F2 F2 ℂ} {y : Fin 7 → F2}
    (h : actQ q e sxInd y ≠ 0) : decodeBit y = 0 := by
  simp only [actQ] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hs := right_ne_zero_of_mul hz
  simp only [sxInd, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hs
  obtain ⟨c, hc⟩ := hs
  have hp := simplex_parity c
  rw [hc] at hp
  rw [decodeBit_of_agree (Fs := {q}) (by simp) hp.1 fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)], hp.2]

theorem one_kron_mulVec_apply {L R : Type} [Fintype L] [DecidableEq L] [Fintype R]
    (G : Matrix R R ℂ) (v : L × R → ℂ) :
    ((1 : Matrix L L ℂ) ⊗ₖ G) *ᵥ v = fun p => ∑ s', G p.2 s' * v (p.1, s') := by
  funext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p.1 (fun b _ hb => Finset.sum_eq_zero fun _ _ =>
    ite_eq_right_iff.2 fun h => absurd h.symm hb)
    (by simp)]
  simp

/-- The decoded logical value of a single-qubit error on `|0̄⟩` is `0`. -/
theorem sCodeF_mulVec_one_eq_zero {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ sxV1) (s : κS → F2) :
    (sCodeF.D *ᵥ φ) (1, s) = 0 := by
  rw [sxV1] at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨q, e⟩, rfl⟩ := hx
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : actQ q e sxInd y = 0
    · rw [hy, mul_zero]
    · have h0 := decodeBit_of_actQ hy
      change DepthOne.sCode.D (eF 1, s) y * _ = 0
      rw [sCode_D_apply, Stab.embed_apply_eq_zero DepthOne.sFrame_zbar
        DepthOne.sFrame_xbar DepthOne.sFrame_dec DepthOne.sZero s
        (by rw [h0]; exact fun h => by simp [eF] at h), star_zero, zero_mul]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, Pi.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [mulVec_smul, Pi.smul_apply, hx, smul_zero]

/-- The decoded syndrome of a code state with at most `k` errors passes the `k`-filter. -/
theorem filt_mulVec_of_mem_errorSpace {k : ℕ} {φ : (Fin 7 → F2) → ℂ}
    (hφ : φ ∈ Steane713.code.errorSpace k) :
    ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt k) *ᵥ (sCodeF.D *ᵥ φ) = sCodeF.D *ᵥ φ := by
  have hP := Submodule.projMatrix_mulVec_of_mem _ hφ
  rw [DepthOne.sFrame.projMatrix_errorSpace DepthOne.sZero k] at hP
  have h1 := congrArg (fun v => (DepthOne.sFrame.embed DepthOne.sZero)ᴴ *ᵥ v) hP
  simp only [mulVec_mulVec, ← Matrix.mul_assoc,
    DepthOne.sFrame.conjTranspose_embed_mul_embed DepthOne.sZero, Matrix.one_mul] at h1
  rw [← mulVec_mulVec] at h1
  rw [one_kron_mulVec_apply]
  funext ⟨x, s⟩
  have h2 := congrFun h1 (eF x, s)
  rw [one_kron_mulVec_apply] at h2
  exact h2

/-- **The decoded output of a single-qubit error on `|0̄⟩`**: logical `0`, syndrome passing the
`1`-filter. -/
theorem prep_mulVec_of_mem_sxV1 {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ sxV1) :
    (projF2 0 ⊗ₖ sCodeF.filt 1) *ᵥ (sCodeF.D *ᵥ φ) = sCodeF.D *ᵥ φ := by
  have hf := filt_mulVec_of_mem_errorSpace (sxV1_le_errorSpace hφ)
  rw [show projF2 0 ⊗ₖ sCodeF.filt 1 = (projF2 0 ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *
      ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt 1) by rw [← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul], ← mulVec_mulVec, hf, projF2_kron_one]
  funext ⟨x, s⟩
  rw [mulVec_diagonal]
  rcases f2_cases x with rfl | rfl
  · simp
  · simp [sCodeF_mulVec_one_eq_zero hφ s]

/-- Without fault: logical `0`, trivial syndrome. -/
theorem prep_mulVec_of_mem_span {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ Submodule.span ℂ {sxInd}) :
    (projF2 0 ⊗ₖ sCodeF.filt 0) *ᵥ (sCodeF.D *ᵥ φ) = sCodeF.D *ᵥ φ := by
  have hf := filt_mulVec_of_mem_errorSpace (span_sxInd_le_errorSpace hφ)
  have h1 : φ ∈ sxV1 := (Submodule.span_le.2 (Set.singleton_subset_iff.2 sxInd_mem_sxV1)) hφ
  rw [show projF2 0 ⊗ₖ sCodeF.filt 0 = (projF2 0 ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *
      ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt 0) by rw [← mul_kronecker_mul, Matrix.mul_one,
        Matrix.one_mul], ← mulVec_mulVec, hf, projF2_kron_one]
  funext ⟨x, s⟩
  rw [mulVec_diagonal]
  rcases f2_cases x with rfl | rfl
  · simp
  · simp [sCodeF_mulVec_one_eq_zero h1 s]

/-- The projector, on the data qubits of a block, of the code states with logical value `0` and
a syndrome passing the `k`-filter. -/
noncomputable def prepProj (k : ℕ) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  sCodeF.Dᴴ * (projF2 0 ⊗ₖ sCodeF.filt k) * sCodeF.D

theorem prepProj_mul_of_col {k : ℕ} {n : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (h : ∀ x, (projF2 0 ⊗ₖ sCodeF.filt k) *ᵥ (sCodeF.D *ᵥ fun d => n d x) =
      sCodeF.D *ᵥ fun d => n d x) : prepProj k * n = n := by
  have key : ∀ x, prepProj k *ᵥ (fun d => n d x) = fun d => n d x := fun x => by
    rw [prepProj, ← mulVec_mulVec, ← mulVec_mulVec, h x, mulVec_mulVec, sCodeF.D_isometry,
      one_mulVec]
  ext d x
  exact congrFun (key x) d

/-- **The columns of the verified preparation decode to `|0⟩` with a filtered syndrome**:
`k = 1` if its columns are single-qubit errors on `|0̄⟩`. -/
theorem prepProj_mul_of_sxV1 {n : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (hn : n ∈ colSub sxV1) :
    prepProj 1 * n = n :=
  prepProj_mul_of_col fun x => prep_mulVec_of_mem_sxV1 (hn x)

/-- `k = 0` if its columns are multiples of `|0̄⟩`. -/
theorem prepProj_mul_of_span {n : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hn : n ∈ colSub (Submodule.span ℂ {sxInd})) : prepProj 0 * n = n :=
  prepProj_mul_of_col fun x => prep_mulVec_of_mem_span (hn x)

end Steane

/-! ### Operators on the data qubits of one block, in decoded coordinates -/

section Decoded

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

variable (Eb) in
/-- **A decoded operator of one Steane block, the workspace and the environments untouched.** -/
noncomputable def envE (Z : Matrix (F2 × (κS → F2)) (F2 × (κS → F2)) ℂ) :
    Matrix (F2 × Sb Eb) (F2 × Sb Eb) ℂ :=
  (Z ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)).submatrix (Equiv.prodAssoc F2 (κS → F2) (EM Eb)).symm
    (Equiv.prodAssoc F2 (κS → F2) (EM Eb)).symm

omit [DecidableEq Eb] in
theorem envE_mul (Z Z' : Matrix (F2 × (κS → F2)) (F2 × (κS → F2)) ℂ) :
    envE Eb Z * envE Eb Z' = envE Eb (Z * Z') := by
  rw [envE, envE, envE, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype Eb] [DecidableEq Eb] in
theorem envE_kron (U : Matrix F2 F2 ℂ) (A : Matrix (κS → F2) (κS → F2) ℂ) :
    envE Eb (U ⊗ₖ A) = U ⊗ₖ (A ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [envE, kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_symm_apply]
  ring

theorem cB_conjT_envE (e₀ : EM Eb) (Z : Matrix (F2 × (κS → F2)) (F2 × (κS → F2)) ℂ) :
    (cB Eb e₀).Dᴴ * envE Eb Z * (cB Eb e₀).D =
      (sCodeF.Dᴴ * Z * sCodeF.D) ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ) := by
  change ((sCodeF.D ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)).submatrix
    (Equiv.prodAssoc F2 (κS → F2) (EM Eb)).symm (Equiv.refl _))ᴴ * _ *
      (sCodeF.D ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)).submatrix
        (Equiv.prodAssoc F2 (κS → F2) (EM Eb)).symm (Equiv.refl _) = _
  rw [envE, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- **An operator on one block in decoded coordinates, pulled back by the product decoder.** -/
theorem gDec_conjT_plD {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Qc : BlockCode Y Lb Rb) (b : B) (Z : Matrix (Lb × Rb) (Lb × Rb) ℂ) :
    (Qc.gDec B)ᴴ * plD b Z * Qc.gDec B = place1 b (Qc.Dᴴ * Z * Qc.D) := by
  rw [plD, BlockCode.gDec, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
    submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id, conjTranspose_piKronecker]
  have h2 := piKron_place1_conj (B := B) (D := Qc.Dᴴ)
    (by rw [conjTranspose_conjTranspose]; exact Qc.D_isometry) b Z
  rw [conjTranspose_piKronecker, conjTranspose_conjTranspose] at h2
  convert h2 using 2

/-- **A decoded operator of one block, in raw coordinates**: an operator on its seven data
qubits (`rawOp`). -/
theorem Wd_conjT_plD_envE (e₀ : EM Eb) (q : Q) (Z : Matrix (F2 × (κS → F2)) (F2 × (κS → F2)) ℂ) :
    (Wd Q e₀)ᴴ * plD q (envE Eb Z) * Wd Q e₀ = rawOp (sCodeF.Dᴴ * Z * sCodeF.D) q := by
  rw [QSpec.Wd_conjTranspose_conj, gDec_conjT_plD, cB_conjT_envE, place1_submatrix_blkM]

/-- **An operator on the data qubits of one block, in decoded coordinates.** -/
theorem Wd_rawOp (e₀ : EM Eb) (q : Q) (N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    Wd Q e₀ * rawOp N q * (Wd Q e₀)ᴴ = plD q (envE Eb (sCodeF.D * N * sCodeF.Dᴴ)) := by
  have h := Wd_conjT_plD_envE e₀ q (sCodeF.D * N * sCodeF.Dᴴ)
  have hN : sCodeF.Dᴴ * (sCodeF.D * N * sCodeF.Dᴴ) * sCodeF.D = N := by
    simp only [← Matrix.mul_assoc, sCodeF.D_isometry, Matrix.one_mul]
    rw [Matrix.mul_assoc, sCodeF.D_isometry, Matrix.mul_one]
  rw [hN] at h
  rw [← h]
  simp only [← Matrix.mul_assoc, Wd_unitary, Matrix.one_mul]
  rw [Matrix.mul_assoc, Wd_unitary, Matrix.mul_one]

theorem plD_envE_filt (e₀ : EM Eb) (q : Q) (r : Q → ℕ) :
    plD q (envE Eb ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt (r q))) =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r := by
  rw [envE_kron, gFilt_single, one_kron_place1]
  rfl

omit [Fintype Eb] [DecidableEq Eb] in
theorem plD_envE_log (q : Q) (L : Matrix F2 F2 ℂ) :
    plD q (envE Eb (L ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ))) =
      place1 q L ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ) := by
  rw [envE_kron, one_kronecker_one, place1_kron_one]

omit [Fintype Eb] [DecidableEq Eb] in
theorem plD_envE_kron (q : Q) (U : Matrix F2 F2 ℂ) (A : Matrix (κS → F2) (κS → F2) ℂ) :
    plD q (envE Eb (U ⊗ₖ A)) =
      place1 q U ⊗ₖ place1 q (A ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)) := by
  rw [envE_kron, plD_kron]

end Decoded

/-! ### The composition of the measurement and preparation gadgets in decoded coordinates -/

section Core

variable {B Y Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Rb]
  [DecidableEq Rb] (Qc : BlockCode Y F2 Rb)

omit [Fintype Y] [DecidableEq Y] in
theorem log_mul_syn_comm (b : B) (P : Matrix F2 F2 ℂ) (G : Matrix (B → Rb) (B → Rb) ℂ) :
    (place1 b P ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ G) =
      ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ G) *
        (place1 b P ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

omit [Fintype Y] [DecidableEq Y] in
theorem proj_log_mul_self (b : B) (a : F2) :
    (place1 b (projF2 a) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *
      (place1 b (projF2 a) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) =
      place1 b (projF2 a) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ) := by
  rw [← mul_kronecker_mul, place1_mul, projF2_mul_self, Matrix.one_mul]

/-- From the output projection `(|0⟩⟨0| ⊗ F) V = V` of a preparation: `F V = V` and
`(|0⟩⟨0| ⊗ 1) V = V`. -/
theorem prep_out_split {b : B} {sv : ℕ}
    {Vd : Matrix ((B → F2) × (B → Rb)) ((B → F2) × (B → Rb)) ℂ}
    (hV : (place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *
      ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) * Vd = Vd) :
    ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) * Vd = Vd ∧
      (place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * Vd = Vd := by
  set P := place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)
  set F := (1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv
  have hFF : F * F = F := Qc.one_kronecker_gFilt_mul_self _ _
  have hPP : P * P = P := proj_log_mul_self b 0
  have hc : P * F = F * P := log_mul_syn_comm b _ _
  constructor
  · rw [← hV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc P F F, hFF]
  · rw [← hV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP]

/-- **The good preparation rectangle in decoded coordinates**: a gadget whose output is
`|0⟩` with a filtered syndrome and whose input, on the filtered states, is projected on the
logical value `x`, acts on them as `|0⟩⟨x|` times a syndrome operator. -/
theorem core_prep {b : B} {x : F2} {sv : ℕ} {r : B → ℕ}
    {Vd : Matrix ((B → F2) × (B → Rb)) ((B → F2) × (B → Rb)) ℂ}
    (hV : (place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *
      ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) * Vd = Vd)
    (hR : Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) =
      Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) *
        (place1 b (projF2 x) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)))
    (hloc : IsBlockLocal (Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r)) {b}) :
    (∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) = place1 b (ket0bra x) ⊗ₖ A) ∧
    ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) *
        (Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r)) =
      Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) := by
  obtain ⟨hFV, hPV⟩ := prep_out_split Qc hV
  obtain ⟨A, hA⟩ := rankOne_of_isBlockLocal x hloc
  have e : (place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *
      (Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r)) *
      (place1 b (projF2 x) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) =
      Vd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) := by
    rw [← Matrix.mul_assoc, hPV, ← hR]
  refine ⟨⟨A, ?_⟩, by rw [← Matrix.mul_assoc, hFV]⟩
  rw [← e]
  exact hA

/-- **The good measurement rectangle in decoded coordinates** (Gottesman, Section 12.3): the
column measurements `M`, preceded by the twist `H` (the transversal Hadamard for an `X`
measurement), project the filtered input on the logical value `o`; the verified preparation `V`
outputs `|0⟩` with a filtered syndrome; the transversal `X̄^o` (`X`) maps it to `|o⟩`. On the
filtered inputs the gadget acts as `|o⟩⟨o| t` times a syndrome operator, and its output passes
the filter of its faults. -/
theorem core_meas {b : B} {o : F2} {t : Matrix F2 F2 ℂ} {sv sx : ℕ} {r : B → ℕ}
    {Xd Vd Md Hd : Matrix ((B → F2) × (B → Rb)) ((B → F2) × (B → Rb)) ℂ}
    {Ax AH : Matrix (B → Rb) (B → Rb) ℂ}
    (hXc : Xd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) =
      place1 b (pauliM o 0) ⊗ₖ Ax)
    (hXp : ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv + sx) * Xd *
        ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) =
      Xd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv))
    (hV : (place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) *
      ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv) * Vd = Vd)
    (hM : Md * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) =
      Md * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) *
        (place1 b (projF2 o) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)))
    (hHp : ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) * Hd *
        ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) =
      Hd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r))
    (hHc : Hd * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) = place1 b t ⊗ₖ AH)
    (hloc : IsBlockLocal (Vd * Md * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r)) {b}) :
    (∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      Xd * Vd * (Md * Hd) * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) =
        place1 b (hZ o * t) ⊗ₖ A) ∧
    ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv + sx) *
        (Xd * Vd * (Md * Hd) * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r)) =
      Xd * Vd * (Md * Hd) * ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r) := by
  set Pin := (1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} r
  set F := (1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv
  set P0 := place1 b (projF2 0) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)
  set Po := place1 b (projF2 o) ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)
  obtain ⟨hFV, hPV⟩ := prep_out_split Qc hV
  obtain ⟨Bm, hB⟩ := rankOne_of_isBlockLocal o hloc
  have h1 : Md * Hd * Pin = Md * Pin * Po * (place1 b t ⊗ₖ AH) := by
    calc Md * Hd * Pin = Md * (Pin * Hd * Pin) := by rw [Matrix.mul_assoc, hHp]
      _ = Md * Pin * (Hd * Pin) := by simp only [Matrix.mul_assoc]
      _ = Md * Pin * Po * (place1 b t ⊗ₖ AH) := by rw [hHc, ← hM]
  have hVd : Vd = F * (P0 * Vd) := by rw [hPV, hFV]
  refine ⟨⟨Ax * Bm * AH, ?_⟩, ?_⟩
  · calc Xd * Vd * (Md * Hd) * Pin = Xd * Vd * (Md * Hd * Pin) := by
          simp only [Matrix.mul_assoc]
      _ = (Xd * F) * (P0 * (Vd * Md * Pin) * Po) * (place1 b t ⊗ₖ AH) := by
          rw [h1]
          conv_lhs => rw [hVd]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hXc, hB, ← mul_kronecker_mul, ← mul_kronecker_mul, place1_mul, place1_mul,
            pauliM_mul_ket0bra]
  · have hF2 : ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv + sx) * Xd * F =
        Xd * F := hXp
    calc _ = ((1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ Qc.gFilt {b} fun _ => sv + sx) * Xd * F *
          (Vd * (Md * Hd) * Pin) := by
          conv_lhs => rw [show Xd * Vd * (Md * Hd) * Pin = Xd * (F * Vd) * (Md * Hd) * Pin by
            rw [hFV]]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hF2]
          conv_rhs => rw [← hFV]
          simp only [Matrix.mul_assoc]
          rfl

end Core

/-! ### Raw operators on the data qubits of one block, decoded -/

section RawDecoded

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

theorem sCodeF_conj_conj (Z : Matrix (F2 × (κS → F2)) (F2 × (κS → F2)) ℂ) :
    sCodeF.D * (sCodeF.Dᴴ * Z * sCodeF.D) * sCodeF.Dᴴ = Z := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sCodeF.D_unitary, Matrix.one_mul, Matrix.mul_assoc,
    sCodeF.D_unitary, Matrix.mul_one]

omit [DecidableEq Eb] in
theorem rawOp_mul (Φ Ψ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (b : Q) :
    rawOp (Eb := Eb) Φ b * rawOp Ψ b = rawOp (Φ * Ψ) b := by
  rw [← place1_submatrix_blkM, ← place1_submatrix_blkM, ← place1_submatrix_blkM,
    submatrix_mul_equiv, place1_mul, ← mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq Q] [Fintype Eb] in
theorem rawOp_one (b : Q) :
    rawOp (Eb := Eb) (1 : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) b = 1 := by
  classical
  rw [← place1_submatrix_blkM, one_kronecker_one, place1_one, submatrix_one_equiv]

/-- **The input projection of the measurement and reset columns, decoded**: if the raw input of
`M` on the data qubits of `q` is projected by `piKronecker W` (the good columns reading the bits
`w`),
then on the inputs passing the `r`-filter (`r + #faulty columns ≤ 1`) `M` reads only the logical
value `decodeBit w`. -/
theorem rp_decoded (e₀ : EM Eb) (q : Q) {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2}
    {Fs : Finset (Fin 7)} {r : Q → ℕ} (hr : r q + Fs.card ≤ 1)
    (hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i)
    {M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (hM : M * rawOp (piKronecker W) q = M) :
    Wd Q e₀ * M * (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r) =
      Wd Q e₀ * M * (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r) *
        (place1 q (projF2 (decodeBit w)) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
  have hP : Wd Q e₀ * M * (Wd Q e₀)ᴴ =
      Wd Q e₀ * M * (Wd Q e₀)ᴴ * plD q (envE Eb (sCodeF.D * piKronecker W * sCodeF.Dᴴ)) := by
    rw [← Wd_rawOp, ← Wd_conj_mul, hM]
  rw [← plD_envE_filt e₀ q r, ← plD_envE_log, hP]
  simp only [Matrix.mul_assoc, plD_mul, envE_mul]
  refine congrArg (Wd Q e₀ * ·) (congrArg (M * ·) (congrArg ((Wd Q e₀)ᴴ * ·)
    (congrArg (plD q) ?_)))
  simp only [← Matrix.mul_assoc]
  exact congrArg _ (rp_sCodeF hr hW)

/-- **The output of the verified preparation, decoded**: if its raw output on the data qubits of
`q` is projected by `prepProj k`, it is `|0⟩` with a syndrome passing the `k`-filter. -/
theorem prep_decoded (e₀ : EM Eb) (q : Q) {k : ℕ}
    {V : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (hV : rawOp (prepProj k) q * V = V) :
    (place1 q (projF2 0) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} fun _ => k) *
        (Wd Q e₀ * V * (Wd Q e₀)ᴴ) = Wd Q e₀ * V * (Wd Q e₀)ᴴ := by
  rw [← plD_envE_filt e₀ q (fun _ => k), ← plD_envE_log, plD_mul, envE_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  conv_rhs => rw [← hV]
  rw [Wd_conj_mul, Wd_rawOp, prepProj, sCodeF_conj_conj]

/-- **A fault-free transversal gate on the data qubits of `q`, decoded**: the GPP and GCP on the
filtered inputs. -/
theorem twist_decoded (e₀ : EM Eb) (q : Q) {T : Fin 7 → Matrix F2 F2 ℂ} {t : Matrix F2 F2 ℂ}
    (hT : sCodeF.IsGab 1 t (piKronecker T) 0) {r : Q → ℕ} (hr : r q ≤ 1) :
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r) *
        (Wd Q e₀ * rawOp (piKronecker T) q * (Wd Q e₀)ᴴ) *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r) =
      Wd Q e₀ * rawOp (piKronecker T) q * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r) ∧
    ∃ A : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      Wd Q e₀ * rawOp (piKronecker T) q * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt {q} r) = place1 q t ⊗ₖ A := by
  rw [← plD_envE_filt e₀ q r, Wd_rawOp, plD_mul, plD_mul, plD_mul, envE_mul, envE_mul, envE_mul]
  have hp := hT.prop (r q) (by omega)
  rw [add_zero] at hp
  obtain ⟨A, hA⟩ := hT.correct (r q) (by omega)
  refine ⟨by rw [hp], place1 q (A ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)), ?_⟩
  rw [hA, plD_envE_kron]

end RawDecoded

end MemTower

end HilbertMB
