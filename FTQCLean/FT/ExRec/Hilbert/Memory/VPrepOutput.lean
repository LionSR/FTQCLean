/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.RectPath

/-!
# The verified preparation of the compiler outputs a filtered logical `|0⟩`

The verified preparation `vK q` of the compiler `QSpec.compile` (Steane code, block-local CP
faults seeing the selected gate, noiseless classical memory) prepares the data block of `q` in
`|0̄⟩`. With at most one faulty location, the data slices of its Kraus operators are single-qubit
errors on `|0̄⟩`, and without fault multiples of `|0̄⟩` (`QSpec.v_mem`). This file turns this into
the preparation part of Theorem 14.1 (the PPP and PCP of Definitions 10.13 and 10.14) in the
decoded coordinates of all the blocks: the output is the logical `|0⟩` on `q` times a syndrome
state passing the filter of the number of faults.

## Main results

* `phiL_phiF_mulVec_of_mem_sxV1`, `phiL_phiF_mulVec_sxInd`: on one block, a single-qubit error on
  `|0̄⟩` decodes to the logical `|0⟩` and passes the `1`-filter; `|0̄⟩` passes the `0`-filter.
* `rawOp_mul_eq_of_mem_colSub`: an operator on the data qubits of a block fixing a subspace `P`
  fixes every raw operator whose data slices have their columns in `P`.
* `QSpec.vprep_decoded` (**Theorem 14.1 for the verified preparation, in the decoded coordinates
  of all the blocks**): every Kraus operator of a stretch `vK q` with at most one faulty location
  outputs the logical `|0⟩` on `q` and a syndrome passing the filter of its number of faults,
  whatever the input.

The gadget is the 92-location verified preparation of the Steane compiler with `t = 1`, with
block-local CP faults seeing the selected gate; Theorem 14.1 for general codes and gadgets is
`HilbertMB.BlockCode.mbSim_correct`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.13, 10.14, Definition 14.8, eq. (14.22), Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh Steane713
  Hamming743

/-! ### One block -/

section Block

/-- A word of the simplex code is an even word of the Hamming code. -/
theorem isSx_check_parity {c : Fin 7 → F2} (hc : IsSx c) :
    checkMatrix *ᵥ c = 0 ∧ parity c = 0 := by
  obtain ⟨a, rfl⟩ := hc
  revert a
  decide

/-- A word at distance at most one from a simplex word has Hamming-decoded parity `0`. -/
theorem decodeBit_eq_zero_of_isSx_update {y : Fin 7 → F2} {i : Fin 7} {z : F2}
    (h : IsSx (Function.update y i z)) : decodeBit y = 0 := by
  have hc := isSx_check_parity h
  rw [AdaptiveCM.decodeBit_of_agree (Fs := {i}) (by simp) hc.1 fun j hj => ?_, hc.2]
  rw [Function.update_of_ne (by simpa using hj)]

/-- The vectors of a block vanishing on the words of nonzero Hamming-decoded parity. -/
def evenDec : Submodule ℂ ((Fin 7 → F2) → ℂ) where
  carrier := {v | ∀ y, decodeBit y ≠ 0 → v y = 0}
  add_mem' ha hb y hy := by simp [ha y hy, hb y hy]
  zero_mem' _ _ := rfl
  smul_mem' c v hv y hy := by simp [hv y hy]

/-- Single-qubit errors on `|0̄⟩` vanish on the words of Hamming-decoded parity `1`. -/
theorem sxV1_le_evenDec : sxV1 ≤ evenDec := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨i, e⟩, rfl⟩ y hy
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [sxInd, ite_eq_right (fun h => hy (decodeBit_eq_zero_of_isSx_update h)), mul_zero]

/-- The logical projector on `|0⟩` of one block, pulled back to the data qubits. -/
theorem phiL_eq : phiL (AdaptiveCM.projL 0) = DepthOne.sFrame.embed DepthOne.sZero *
    (AdaptiveCM.projL 0 ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *
      (DepthOne.sFrame.embed DepthOne.sZero)ᴴ := by
  simp [phiL, DepthOne.sCode]

/-- **The `s`-filter of one block pulled back to the data qubits is the projector on the code
states with at most `s` errors** (Definition 10.7). -/
theorem phiF_eq (s : ℕ) : phiF s = (Steane713.code.errorSpace s).projMatrix := by
  rw [DepthOne.sFrame.projMatrix_errorSpace DepthOne.sZero]
  simp [phiF, DepthOne.sCode]

/-- `|0̄⟩` is a codeword of the Steane code. -/
theorem sxInd_mem_codeSpace : sxInd ∈ Steane713.code.codeSpace := by
  have e : Gadget.steaneZeroState css = sxInd := by
    funext y
    simp only [Gadget.steaneZeroState, CSSCode.cosetState, sxInd]
    by_cases h : IsSx y
    · rw [ite_eq_left h, ite_eq_left (by rw [sub_zero]; exact (isSx_iff_mem y).1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((isSx_iff_mem y).2 (by rwa [sub_zero] at h'))]
  have h := Gadget.steaneZeroState_mem_codeSpace css
  rw [e] at h
  exact h

/-- The single-qubit operator `e` on the qubit `i` of a block, as a matrix. -/
theorem place1_mulVec (i : Fin 7) (e : Matrix F2 F2 ℂ) (φ : (Fin 7 → F2) → ℂ) :
    place1 i e *ᵥ φ = actQ i e φ := by
  funext d
  simp only [mulVec, dotProduct, CompiledEC.place1_apply, actQ]
  have h : ∀ z, e (d i) z * φ (Function.update d i z) = ∑ d', if d' = Function.update d i z
      then e (d i) (d' i) * φ d' else 0 := fun z => by
    rw [Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ => ?_
  by_cases hd : ∀ c, c ≠ i → d c = d' c
  · rw [ite_eq_left hd, Finset.sum_eq_single (d' i)]
    · rw [ite_eq_left]
      funext c
      by_cases hc : c = i
      · subst hc; simp
      · rw [Function.update_of_ne hc, hd c hc]
    · intro z _ hz
      rw [ite_eq_right]
      rintro rfl
      exact hz (by simp)
    · simp
  · rw [ite_eq_right hd, zero_mul]
    refine (Finset.sum_eq_zero fun z _ => ite_eq_right ?_).symm
    rintro rfl
    exact hd fun c hc => (Function.update_of_ne hc _ _).symm

/-- Single-qubit errors on `|0̄⟩` are code states with at most one error. -/
theorem sxV1_le_errorSpace : sxV1 ≤ Steane713.code.errorSpace 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨i, e⟩, rfl⟩
  change actQ i e sxInd ∈ _
  rw [StabCode.errorSpace_eq_filterSpace, ← place1_mulVec]
  exact QCode.mulVec_mem_filterSpace ((isSupportedOn_place1 i e).mem_siteErrors (by simp))
    sxInd_mem_codeSpace

/-- `|0̄⟩` is a code state without error. -/
theorem sxInd_mem_errorSpace_zero : sxInd ∈ Steane713.code.errorSpace 0 :=
  Submodule.subset_span ⟨1, by simp, sxInd, sxInd_mem_codeSpace, by simp⟩

/-- The decoded form of a vector vanishing on the words of Hamming-decoded parity `1` has
logical value `0`. -/
theorem projL_kron_mulVec_embed {v : (Fin 7 → F2) → ℂ} (hv : v ∈ evenDec) :
    (AdaptiveCM.projL 0 ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *ᵥ
        ((DepthOne.sFrame.embed DepthOne.sZero)ᴴ *ᵥ v) =
      (DepthOne.sFrame.embed DepthOne.sZero)ᴴ *ᵥ v := by
  funext ⟨x, s⟩
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single s]
  · simp only [kroneckerMap_apply, AdaptiveCM.projL_apply, one_apply_eq, mul_one, true_and]
    by_cases hx : x 0 = 0
    · rw [ite_eq_left hx, one_mul]
    · rw [ite_eq_right hx, zero_mul, mulVec, dotProduct]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      by_cases hy : v y = 0
      · rw [hy, mul_zero]
      · have hd : decodeBit y ≠ x 0 := by
          rw [show decodeBit y = 0 by by_contra h; exact hy (hv y h)]
          exact Ne.symm hx
        rw [conjTranspose_apply, Stab.embed_apply_eq_zero DepthOne.sFrame_zbar DepthOne.sFrame_xbar
          DepthOne.sFrame_dec DepthOne.sZero s hd, star_zero, zero_mul]
  · intro s' _ hs
    simp [kroneckerMap_apply, Ne.symm hs]
  · simp
  · intro x' _ hx
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp [kroneckerMap_apply, AdaptiveCM.projL_apply, Ne.symm hx]
  · simp

/-- A vector vanishing on the words of Hamming-decoded parity `1` is fixed by the logical
projector on `|0⟩`. -/
theorem phiL_mulVec_of_mem_evenDec {v : (Fin 7 → F2) → ℂ} (hv : v ∈ evenDec) :
    phiL (AdaptiveCM.projL 0) *ᵥ v = v := by
  rw [phiL_eq, ← mulVec_mulVec, ← mulVec_mulVec, projL_kron_mulVec_embed hv, mulVec_mulVec,
    DepthOne.sFrame.embed_mul_conjTranspose, one_mulVec]

/-- **One block: single-qubit errors on `|0̄⟩`** (Theorem 14.1 for the preparation gadget, the
output of a preparation with one fault): every vector of the span of the single-qubit errors on
`|0̄⟩` decodes to the logical `|0⟩` and passes the `1`-filter. -/
theorem phiL_phiF_mulVec_of_mem_sxV1 {v : (Fin 7 → F2) → ℂ} (hv : v ∈ sxV1) :
    phiL (AdaptiveCM.projL 0) *ᵥ v = v ∧ phiF 1 *ᵥ v = v :=
  ⟨phiL_mulVec_of_mem_evenDec (sxV1_le_evenDec hv), by
    rw [phiF_eq, Submodule.projMatrix_mulVec_eq_self_iff]
    exact sxV1_le_errorSpace hv⟩

/-- **One block: `|0̄⟩`** decodes to the logical `|0⟩` with the trivial syndrome. -/
theorem phiL_phiF_mulVec_sxInd :
    phiL (AdaptiveCM.projL 0) *ᵥ sxInd = sxInd ∧ phiF 0 *ᵥ sxInd = sxInd :=
  ⟨(phiL_phiF_mulVec_of_mem_sxV1 sxInd_mem_sxV1).1, by
    rw [phiF_eq, Submodule.projMatrix_mulVec_eq_self_iff]
    exact sxInd_mem_errorSpace_zero⟩

end Block

/-! ### From the data slices to raw operators -/

section Raw

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type}

omit [Fintype Q] in
/-- The qubits of the data and ancilla blocks in the coordinates `regE`. -/
theorem regE_fst_ιP (q : Q) (v : Fin 3 × Fin 7 → F2)
    (u : (Compl (ιP q) → F2) × (Q × MQ → Eb))
    (p : Fin 3 × Fin 7) : (regE (ιP_injective q) Eb (v, u)).1 (ιP q p) = v p :=
  glueE_inl (eSplit (ιP_injective q)) v u.1 p

omit [Fintype Q] in
/-- The other qubits in the coordinates `regE`. -/
theorem regE_fst_compl (q : Q) (v : Fin 3 × Fin 7 → F2)
    (u : (Compl (ιP q) → F2) × (Q × MQ → Eb)) (g : Compl (ιP q)) :
    (regE (ιP_injective q) Eb (v, u)).1 g.val = u.1 g :=
  glueE_inr (eSplit (ιP_injective q)) v u.1 g

omit [Fintype Q] in
/-- Two configurations agree outside the data qubits of `q` iff their ancilla blocks and the
rest agree. -/
theorem restEq_regE_iff (q : Q) (v w : Fin 3 × Fin 7 → F2)
    (u u' : (Compl (ιP q) → F2) × (Q × MQ → Eb)) :
    RestEq q (regE (ιP_injective q) Eb (v, u)) (regE (ιP_injective q) Eb (w, u')) ↔
      (b1 v = b1 w ∧ b2 v = b2 w) ∧ u = u' := by
  have hd : ∀ (p : Fin 3 × Fin 7) (i : Fin 7), p.1 ≠ 0 → ιP q p ≠ (q, dq i) := fun p i hp h => by
    simp only [ιP, dq, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
    exact hp (by rw [h])
  have hc : ∀ (g : Compl (ιP q)) (i : Fin 7), g.val ≠ (q, dq i) :=
    fun g i h => g.property (0, i) h.symm
  constructor
  · rintro ⟨h1, h2⟩
    have hp : ∀ p : Fin 3 × Fin 7, p.1 ≠ 0 → v p = w p := fun p hp => by
      have := h1 (ιP q p) fun i => hd p i hp
      rwa [regE_fst_ιP, regE_fst_ιP] at this
    refine ⟨⟨funext fun i => hp (1, i) (by simp), funext fun i => hp (2, i) (by simp)⟩,
      Prod.ext (funext fun g => ?_) h2⟩
    have := h1 g.val (hc g)
    rwa [regE_fst_compl, regE_fst_compl] at this
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨fun x hx => ?_, rfl⟩
    obtain ⟨y, rfl⟩ := (eSplit (ιP_injective q)).surjective x
    rcases y with p | g
    · change (regE (ιP_injective q) Eb (v, u)).1 (ιP q p) = (regE (ιP_injective q) Eb (w, u)).1
        (ιP q p)
      rw [regE_fst_ιP, regE_fst_ιP]
      obtain ⟨c, i⟩ := p
      fin_cases c
      · exact absurd rfl (hx i)
      · exact congrFun h1 i
      · exact congrFun h2 i
    · change (regE (ιP_injective q) Eb (v, u)).1 g.val = (regE (ιP_injective q) Eb (w, u)).1 g.val
      rw [regE_fst_compl, regE_fst_compl]

set_option synthInstance.maxSize 1024 in
/-- An operator on the data qubits of `q` in the coordinates `regE` acts on the data block of
`V` only. -/
theorem rawOp_submatrix_regE [DecidableEq Eb] (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (q : Q) :
    (rawOp (Eb := Eb) Φ q).submatrix (regE (ιP_injective q) Eb) (regE (ιP_injective q) Eb) =
      lift0 Φ ⊗ₖ (1 : Matrix ((Compl (ιP q) → F2) × (Q × MQ → Eb))
        ((Compl (ιP q) → F2) × (Q × MQ → Eb)) ℂ) := by
  ext ⟨v, u⟩ ⟨w, u'⟩
  have hdat : ∀ (v : Fin 3 × Fin 7 → F2) (u : (Compl (ιP q) → F2) × (Q × MQ → Eb)),
      (fun i => (regE (ιP_injective q) Eb (v, u)).1 (q, dq i)) = b0 v :=
    fun v u => funext fun i => regE_fst_ιP q v u (0, i)
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  unfold rawOp
  rw [hdat, hdat]
  simp only [restEq_regE_iff, lift0, of_apply]
  by_cases h1 : b1 v = b1 w ∧ b2 v = b2 w
  · by_cases h2 : u = u'
    · simp [h1, h2]
    · simp [h2]
  · simp [h1]

/-- An operator fixing `P` fixes every operator whose columns lie in `P`. -/
theorem mul_eq_of_mem_colSub {Φ M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {P : Submodule ℂ ((Fin 7 → F2) → ℂ)} (hΦ : ∀ v ∈ P, Φ *ᵥ v = v) (hM : M ∈ colSub P) :
    Φ * M = M := by
  ext d d'
  exact congrFun (hΦ _ (hM d')) d

/-- An operator on the data block of `V` fixes `W` if it fixes all the slices of `W`. -/
theorem lift0_mul_eq_of_vsl {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {W : Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    (h : ∀ b c b' c', Φ * vsl b c b' c' W = vsl b c b' c' W) : lift0 Φ * W = W := by
  ext v v'
  have h1 := congrFun (congrFun (h (b1 v) (b2 v) (b1 v') (b2 v')) (b0 v)) (b0 v')
  rw [← vsl_lift0_mul'] at h1
  simpa only [vsl, of_apply, gl_b] using h1

set_option synthInstance.maxSize 1024 in
/-- **From the data slices to a raw operator**: an operator `Φ` on the data qubits of the block
`q` fixing the subspace `P` fixes every raw operator whose slices between configurations of the
ancilla blocks of `q`, the rest of the register and the environments have their columns in
`P`. -/
theorem rawOp_mul_eq_of_mem_colSub [Fintype Eb] {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (q : Q)
    {P : Submodule ℂ ((Fin 7 → F2) → ℂ)} (hΦ : ∀ v ∈ P, Φ *ᵥ v = v)
    {N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (h : ∀ (u u' : (Compl (ιP q) → F2) × (Q × MQ → Eb)) (b c b' c' : Fin 7 → F2),
      vsl b c b' c' (esl u u' (N.submatrix (regE (ιP_injective q) Eb)
        (regE (ιP_injective q) Eb))) ∈ colSub P) :
    rawOp (Eb := Eb) Φ q * N = N := by
  classical
  set ψ := regE (ιP_injective q) Eb
  have key : (rawOp Φ q * N).submatrix ψ ψ = N.submatrix ψ ψ := by
    rw [← submatrix_mul_equiv (rawOp Φ q) N ψ ψ ψ, rawOp_submatrix_regE]
    refine esl_ext fun u u' => ?_
    rw [esl_kron_one_mul]
    exact lift0_mul_eq_of_vsl fun b c b' c' => mul_eq_of_mem_colSub hΦ (h u u' b c b' c')
  have h2 := congrArg (fun M => M.submatrix ψ.symm ψ.symm) key
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h2

end Raw

/-! ### Decoded coordinates -/

section Decoded

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **A raw fixed point in decoded coordinates**: if `X` is the raw operator `R` in decoded
coordinates and `R N = N`, then `X` fixes the decoded form of `N`. -/
theorem mul_Wd_conj_eq_of_raw (e₀ : EM Eb)
    {X : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ}
    {R N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (hX : (Wd Q e₀)ᴴ * X * Wd Q e₀ = R) (hN : R * N = N) :
    X * (Wd Q e₀ * N * (Wd Q e₀)ᴴ) = Wd Q e₀ * N * (Wd Q e₀)ᴴ := by
  have hWW' : Wd Q e₀ * (Wd Q e₀)ᴴ = 1 := Wd_unitary Q e₀
  calc X * (Wd Q e₀ * N * (Wd Q e₀)ᴴ)
      = Wd Q e₀ * ((Wd Q e₀)ᴴ * X * Wd Q e₀ * N) * (Wd Q e₀)ᴴ := by
        simp only [← Matrix.mul_assoc, hWW', Matrix.one_mul]
    _ = _ := by rw [hX, hN]

/-- The projector of one qubit on `0`, as an operator on the logical qubit. -/
theorem hZ_zero_submatrix_eF : (hZ 0).submatrix eF.symm eF.symm = AdaptiveCM.projL 0 := by
  ext x x'
  have hx : x = x' ↔ x 0 = x' 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Fin.fin_one_eq_zero i, h]⟩
  rw [AdaptiveCM.projL_apply, submatrix_apply, hZ, of_apply]
  change (if x 0 = x' 0 ∧ x' 0 = 0 then (1 : ℂ) else 0) = if x = x' ∧ x 0 = 0 then 1 else 0
  by_cases h : x 0 = x' 0
  · simp [hx.2 h]
  · simp [h, mt hx.1 h]

end Decoded

namespace QSpec

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- **Theorem 14.1 for the verified preparation, in the decoded coordinates of all the blocks**
(the PPP and PCP of Definitions 10.13 and 10.14, with eq. (14.22)): whatever the input, every
Kraus operator of a stretch `vK q` of the compiled circuit (the locations `L`, those of the
stretch) with at most one faulty location outputs the logical `|0⟩` on the block `q` and a
syndrome of `q` passing the filter of its number of faults. -/
theorem vprep_decoded (e₀ : EM Eb) (j : Fin (n + 2)) (q : Q) (s0 : ℕ)
    (hlen : s0 + 92 ≤ (A.kind j).len) (hstr : ∀ l < 92, segOp (A.kind j) (s0 + l) = vK q l)
    (hF : (A.stretchFaults F' j s0 92).card ≤ 1) {L : List (Fin (A.nc + 2))}
    (hL : L = finRng (A.nc + 2) (A.off j + s0) 92) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization L) :
    (place1 q (hZ 0) ⊗ₖ place1 q ((cB Eb e₀).filt (A.stretchFaults F' j s0 92).card)) *
        (Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ) =
      Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ := by
  have hbd : A.off j + s0 + 92 ≤ A.nc + 2 := by
    have := A.off_add_len_le_nc j
    omega
  obtain ⟨p', e1, -⟩ := A.pathOp_finRng r (A.off j + s0) 92 hbd L hL m p
  rw [e1]
  have hv := A.v_mem r.toLocal j q s0 hlen hstr hF m p'
  have hLog : rawOp (phiL (AdaptiveCM.projL 0)) q *
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j + s0) 92).fam m).op p' =
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j + s0) 92).fam m).op p' :=
    rawOp_mul_eq_of_mem_colSub q (fun _ hv => (phiL_phiF_mulVec_of_mem_sxV1 hv).1)
      fun u u' b c b' c' => (hv u u' b c b' c').1
  have hFl : rawFilt (A.stretchFaults F' j s0 92).card q *
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j + s0) 92).fam m).op p' =
      ((CKFam.chain r.toLocal.toRealization.locN (A.off j + s0) 92).fam m).op p' := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hF with h0 | h1
    · rw [h0]
      refine rawOp_mul_eq_of_mem_colSub q (P := Submodule.span ℂ {sxInd}) (fun v hv => ?_)
        fun u u' b c b' c' => (hv u u' b c b' c').2 fun l _ hl => ?_
      · obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hv
        rw [mulVec_smul, phiL_phiF_mulVec_sxInd.2]
      · rw [Finset.card_eq_zero] at h0
        rw [h0] at hl
        exact Finset.notMem_empty _ hl
    · rw [h1]
      exact rawOp_mul_eq_of_mem_colSub q (fun _ hv => (phiL_phiF_mulVec_of_mem_sxV1 hv).2)
        fun u u' b c b' c' => (hv u u' b c b' c').1
  have hsplit : place1 q (hZ 0) ⊗ₖ place1 q ((cB Eb e₀).filt (A.stretchFaults F' j s0 92).card) =
      (place1 q (hZ 0) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ
          place1 q ((cB Eb e₀).filt (A.stretchFaults F' j s0 92).card)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplit, Matrix.mul_assoc, mul_Wd_conj_eq_of_raw e₀ (Wd_filt_eq e₀ _ q) hFl,
    mul_Wd_conj_eq_of_raw e₀ (by rw [Wd_log_eq, hZ_zero_submatrix_eF]) hLog]

end QSpec

end MemTower

end HilbertMB
