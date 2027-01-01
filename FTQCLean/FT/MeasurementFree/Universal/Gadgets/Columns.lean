/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Columns
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Decoded

/-!
# Gadgets performed column by column, in decoded coordinates (Section 15.3.1)

The gadget of a transversal location consists of seven locations, one for every column of the
data wires, followed by locations on no wire. This file reduces its correctness to the
transversal operators on the data wires whose good columns are combinations of the column gates
of the location (`MFGad.gadOK_of_columns`). The other files on transversal gadgets supply the
column gates and the correctness of these operators.

## The argument

The blocks of the location carry the codes `MFGad.dCode` of the data wires, the Steane code on a
qubit and the repetition code on a bit, with the workspace and the environments in the syndrome
register (`MFGad.codeE_D`, `MFGad.codeE_filt`, `MFGad.isGaCoh_of_reindex`). Between
configurations of the workspaces and the environments, a location of the column `i` is a
transversal operator with the single nontrivial column `i`, a combination of the column gates if
the location is not faulty; the padding locations act on no block and only multiply the slices by
scalars (`MFGad.dslice_chain_mem_of_idle`). The gadget properties hold if they hold for every
slice (`MFGad.isGaCoh_envExt_of_slices`).

## Main statements

* `MFGad.isGaCoh_of_reindex`, `MFGad.isGaCoh_envExt_of_slices`, `MFGad.isGaCoh_of_mem_span`:
  gadget properties of relabelled codes, of codes with environments, and of combinations.
* `MFGad.gadOK_of_columns`: the gadget of a location performed column by column is correct.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

open CompiledEC (WSb)

/-! ### The gadget of a location acts on the blocks of the location -/

section Support

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- The locations of the gadget of a location act on the blocks of its wires. -/
theorem gad_supp_subset (k : WLoc W) (l : ℕ) :
    ((mfGad W).gad k l).supp ⊆ k.supp ×ˢ univ := by
  change ((gadL k).getD l (WLoc.idle ∅)).supp ⊆ _
  rcases getD_mem_or (gadL k) l (WLoc.idle ∅) with h | h
  · exact supp_subset_of_mem_gadL h
  · rw [h]
    exact Finset.empty_subset _

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The gadget of a location acts, grouped by block, on the blocks of the location.** -/
theorem isSupportedOn_gOp_gad (k : WLoc W) (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb)))
    (a0 N : ℕ) (hloc : ∀ l ≤ N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).gad k l).supp)
    (p : (KFam.chain f a0 (N + 1)).idx) :
    Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb))
      (CompiledEC.gOp ((KFam.chain f a0 (N + 1)).op p)) k.supp :=
  CompiledEC.isSupportedOn_gOp (T := k.supp ×ˢ univ)
    (DepthOne.isBlockLocal_chain f a0 (N + 1)
      (fun i hi x => Matrix.IsSupportedOn.mono (hloc i (by omega) x) (gad_supp_subset k i))
      _ le_rfl p)
    fun x hx => (Finset.mem_product.1 hx).1

end Support

/-! ### Gadget properties for families of codes -/

section Families

open BlockCode EnvCode EnvSlice

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]

/-- **Gadget properties for codes read through bijections of the registers**: if every code
`Q b` is the code `Q₀ b` with its physical register relabelled by `β` and its syndrome register
by `α`, the gadget properties for the codes `Q₀ b` give those for the codes `Q b`. -/
theorem isGaCoh_of_reindex {Y₀ R₀ : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype R₀]
    [DecidableEq R₀] {Q₀ : B → BlockCode Y₀ Lb R₀} {Q : B → BlockCode Y Lb Rb} (β : Y₀ ≃ Y)
    (α : Rb ≃ R₀) (hD : ∀ b, (Q b).D = (Q₀ b).D.submatrix (Prod.map id α) β.symm)
    (hF : ∀ b r, (Q b).filt r = ((Q₀ b).filt r).submatrix α α) {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ}
    (h : IsGaCoh Q₀ t S G
      (op.submatrix (Equiv.piCongrRight fun _ => β) (Equiv.piCongrRight fun _ => β)) s) :
    IsGaCoh Q t S G op s := by
  set E : (B → Lb) × (B → Rb) ≃ (B → Lb) × (B → R₀) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => α)
  set Fb : (B → Y₀) ≃ (B → Y) := Equiv.piCongrRight fun _ => β
  have hdec : fDec Q = (fDec Q₀).submatrix E Fb.symm := by
    ext ⟨x, ρ⟩ τ
    simp only [fDec, submatrix_apply, piKron_apply, hD]
    rfl
  have hconj : fDec Q * op * (fDec Q)ᴴ =
      (fDec Q₀ * op.submatrix Fb Fb * (fDec Q₀)ᴴ).submatrix E E := by
    have hop : op = (op.submatrix Fb Fb).submatrix Fb.symm Fb.symm := by
      rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rw [hdec, conjTranspose_submatrix]
    conv_lhs => rw [hop]
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have hfilt : ∀ r, (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q₀ S r).submatrix E E := by
    intro r
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp only [kroneckerMap_apply, submatrix_apply, fFilt, piKron_apply]
    refine congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
    split_ifs with hb
    · rw [hF]
      rfl
    · simp [E, Matrix.one_apply, α.injective.eq_iff]
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := CompiledEC.isSupportedOn_submatrix_piCongr h.supp β.symm
    convert h1 using 1
    ext σ τ
    exact congrArg₂ op (funext fun b => (β.apply_symm_apply (σ b)).symm)
      (funext fun b => (β.apply_symm_apply (τ b)).symm)
  · rw [hconj, hfilt, hfilt]
    simp only [submatrix_mul_equiv]
    rw [h.gpp r hr]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    refine ⟨fun g => (A g).submatrix (Equiv.piCongrRight fun _ => α)
      (Equiv.piCongrRight fun _ => α), ?_⟩
    rw [hconj, hfilt, submatrix_mul_equiv, hA]
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp only [submatrix_apply, Matrix.sum_apply, kroneckerMap_apply]
    rfl

variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq B] in
/-- **The decoder of blocks with environments carried in the syndromes** is the decoder of the
blocks without environments times the identity on the environments. -/
theorem fDec_envExt (Q : B → BlockCode Y Lb Rb) (e₀ : E) :
    fDec (fun b => (Q b).envExt E e₀) = (fDec Q ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)).submatrix
      (eD B E Lb Rb) (BlockCode.pairEquiv B Y E) := by
  ext ⟨x, q⟩ f
  change ∏ b, ((Q b).D ⊗ₖ (1 : Matrix E E ℂ)) ((x b, (q b).1), (q b).2) (f b) = _
  simp only [submatrix_apply, kroneckerMap_apply, one_apply_pi, Finset.prod_mul_distrib]
  rfl

/-- The filters of blocks with environments carried in the syndromes. -/
theorem one_kronecker_fFilt_envExt (Q : B → BlockCode Y Lb Rb) (e₀ : E) (S : Finset B)
    (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt (fun b => (Q b).envExt E e₀) S r =
      (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) ⊗ₖ
        (1 : Matrix (B → E) (B → E) ℂ)).submatrix (eD B E Lb Rb) (eD B E Lb Rb) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  have hf : ∀ b, (if b ∈ S then ((Q b).envExt E e₀).filt (r b) else 1) =
      (if b ∈ S then (Q b).filt (r b) else 1) ⊗ₖ (1 : Matrix E E ℂ) := by
    intro b
    split_ifs
    · rfl
    · rw [one_kronecker_one]
  simp only [fFilt, submatrix_apply, kroneckerMap_apply, piKron_apply, hf, one_apply_pi,
    Finset.prod_mul_distrib]
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply]
  rw [mul_assoc]
  rfl

/-- **Conjugation by the decoder of blocks with environments**, in regrouped coordinates. -/
theorem conj_fDec_envExt (Q : B → BlockCode Y Lb Rb) (e₀ : E)
    (op : Matrix (B → Y × E) (B → Y × E) ℂ) :
    fDec (fun b => (Q b).envExt E e₀) * op * (fDec (fun b => (Q b).envExt E e₀))ᴴ =
      ((fDec Q ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
          op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y E).symm *
          ((fDec Q)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))).submatrix
        (eD B E Lb Rb) (eD B E Lb Rb) := by
  have hop : op = (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
    E).symm).submatrix (BlockCode.pairEquiv B Y E)
      (BlockCode.pairEquiv B Y E) := by
    simp [submatrix_submatrix]
  rw [fDec_envExt, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  conv_lhs => rw [hop]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

/-- **Gadget properties up to the labels for blocks with environments** (Theorem 10.1 for
several codes): an operator supported on `S` all of whose environment slices are correct up to
the labels for the codes `Q b` is correct up to the labels for the codes with environments. -/
theorem isGaCoh_envExt_of_slices {Q : B → BlockCode Y Lb Rb} (e₀ : E) {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y × E) (B → Y × E) ℂ} {s : ℕ}
    (hsupp : Matrix.IsSupportedOn (X := fun _ : B => Y × E) op S)
    (h : ∀ u u' : B → E,
      IsGaCoh Q t S G (esl u u' (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv
        B Y E).symm)) s) :
    IsGaCoh (fun b => (Q b).envExt E e₀) t S G op s := by
  have hX : ∀ (u u' : B → E) (C : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ),
      esl u u' ((fDec Q ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
        op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y E).symm *
        ((fDec Q)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) * (C ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))) =
        fDec Q * esl u u' (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
          E).symm) * (fDec Q)ᴴ * C := by
    intro u u' C
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [conj_fDec_envExt, one_kronecker_fFilt_envExt, one_kronecker_fFilt_envExt,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
    congr 1
    refine esl_ext fun u u' => ?_
    rw [hX]
    simp only [esl_mul_kron_one, esl_kron_one_mul]
    exact (h u u').gpp r hr
  · have hA : ∀ u u' : B → E, ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ,
        fDec Q * esl u u' (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
          E).symm) * (fDec Q)ᴴ *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) = ∑ g, G.op g ⊗ₖ A g :=
      fun u u' => (h u u').gcp r hr
    choose A hA using hA
    refine ⟨fun g => Matrix.of fun q q' => A (fun b => (q b).2) (fun b => (q' b).2) g
      (fun b => (q b).1) (fun b => (q' b).1), ?_⟩
    rw [conj_fDec_envExt, one_kronecker_fFilt_envExt, submatrix_mul_equiv]
    ext ⟨x, q⟩ ⟨x', q'⟩
    have h1 := congrFun (congrFun (hA (fun b => (q b).2) (fun b => (q' b).2))
      (x, fun b => (q b).1)) (x', fun b => (q' b).1)
    rw [← hX] at h1
    refine h1.trans ?_
    simp only [Matrix.sum_apply, kroneckerMap_apply, of_apply]

/-- **Linear combinations of gadgets correct up to the labels are correct up to the labels.** -/
theorem isGaCoh_of_mem_span {Q : B → BlockCode Y Lb Rb} {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {s : ℕ}
    {P : Set (Matrix (B → Y) (B → Y) ℂ)} (hP : ∀ M ∈ P, IsGaCoh Q t S G M s)
    {M : Matrix (B → Y) (B → Y) ℂ} (hM : M ∈ Submodule.span ℂ P) :
    IsGaCoh Q t S G M s := by
  induction hM using Submodule.span_induction with
  | mem x hx => exact hP x hx
  | zero => exact ⟨Matrix.IsSupportedOn.zero S, fun _ _ => by simp, fun _ _ => ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.supp.add hy.supp, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [Matrix.mul_add, Matrix.add_mul]
      rw [hx.gpp r hr, hy.gpp r hr]
    · obtain ⟨A, hA⟩ := hx.gcp r hr
      obtain ⟨A', hA'⟩ := hy.gcp r hr
      refine ⟨A + A', ?_⟩
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hA, hA', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [Pi.add_apply, kronecker_add]
  | smul c x _ hx =>
    refine ⟨hx.supp.smul c, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [hx.gpp r hr]
    · obtain ⟨A, hA⟩ := hx.gcp r hr
      refine ⟨c • A, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, Finset.smul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [Pi.smul_apply, kronecker_smul]

/-- **On no block, every operator is correct up to the labels for the identity.** -/
theorem isGaCoh_of_isEmpty [IsEmpty B] (Q : B → BlockCode Y Lb Rb) (t : ℕ) (S : Finset B)
    (op : Matrix (B → Y) (B → Y) ℂ) (s : ℕ) : IsGaCoh Q t S (KFam.unitFam 1) op s := by
  have hF : ∀ r, fFilt Q S r = 1 := fun r => by
    ext σ τ
    rw [Subsingleton.elim σ τ, Matrix.one_apply_eq]
    simp [fFilt, piKron_apply]
  refine ⟨⟨fun σ τ ⟨v, _, _⟩ => isEmptyElim v, fun σ τ σ' τ' _ _ _ _ => by
    rw [Subsingleton.elim σ σ', Subsingleton.elim τ τ']⟩, fun r _ => ?_, fun r _ => ?_⟩
  · rw [hF, hF, one_kronecker_one, Matrix.one_mul]
  · set x₀ : B → Lb := fun b => isEmptyElim b
    refine ⟨fun _ => Matrix.of fun σ τ => (fDec Q * op * (fDec Q)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r)) (x₀, σ) (x₀, τ), ?_⟩
    change _ = ∑ _ : Unit, (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ _
    rw [Fintype.sum_unique]
    ext ⟨x, σ⟩ ⟨x', τ⟩
    obtain rfl := Subsingleton.elim x x₀
    obtain rfl := Subsingleton.elim x' x₀
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, of_apply]

end Families

/-! ### The codes of the blocks with their environments -/

section Codes

variable {W : Type} {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The codes of the data wires of the blocks**: the repetition code on a block of a bit, the
Steane code on a block of a qubit. -/
noncomputable def dCode (bit : W → Bool) (w : W) :
    BlockCode (Fin 7 → F2) F2 (MemTower.κS → F2) :=
  if bit w then repCode else MemTower.sCodeF

/-- **The decoder of a block with its environments**, as the decoder of the code of its data
wires with the workspace and the environments in the syndrome register. -/
theorem codeE_D (bit : W → Bool) (e : W × ECQ2 → Eb) (e₀ : EnvE2 Eb) (w : W) :
    (envCodes mfCode.code bit e w).D =
      ((dCode bit w).envExt (EnvE2 Eb) e₀).D.submatrix
        (Prod.map id (Equiv.prodAssoc (MemTower.κS → F2) WSb (ECQ2 → Eb)))
        (blkEquiv2 Eb).symm := by
  ext ⟨l, ⟨s, wk⟩, env⟩ ⟨y, env'⟩
  have hb : (blkEquiv2 Eb).symm (y, env') =
      ((wkEquiv.symm y).1, ((wkEquiv.symm y).2, env')) := rfl
  simp only [envCodes, mfCode, mfCodeOf, dCode, BlockCode.envExt, BlockCode.reindexY_D,
    submatrix_apply, kroneckerMap_apply, hb, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, Equiv.coe_refl, Matrix.one_apply, Prod.mk.injEq]
  rw [mul_assoc, ite_zero_mul_ite_zero, one_mul]

/-- **The filters of a block with its environments**, as the filters of the code of its data
wires with the workspace and the environments in the syndrome register. -/
theorem codeE_filt (bit : W → Bool) (e : W × ECQ2 → Eb) (e₀ : EnvE2 Eb) (w : W) (r : ℕ) :
    (envCodes mfCode.code bit e w).filt r =
      (((dCode bit w).envExt (EnvE2 Eb) e₀).filt r).submatrix
        (Equiv.prodAssoc (MemTower.κS → F2) WSb (ECQ2 → Eb))
        (Equiv.prodAssoc (MemTower.κS → F2) WSb (ECQ2 → Eb)) := by
  ext ⟨⟨s, wk⟩, env⟩ ⟨⟨s', wk'⟩, env'⟩
  simp only [envCodes, mfCode, mfCodeOf, dCode, BlockCode.envExt, BlockCode.reindexY_filt,
    submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [mul_assoc, ite_zero_mul_ite_zero, one_mul]

end Codes

/-! ### Data slices of gadgets performed column by column -/

section Slices

open CompiledEC
open scoped Pointwise

variable {W : Type} [Fintype W] [DecidableEq W] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

omit [Fintype W] [Fintype Eb] [DecidableEq Eb] in
/-- The column operators of a sum of operators are the sums of their column operators. -/
theorem colK_sum {ι : Type} (t : Finset ι) (u u' : W → EnvE2 Eb)
    (N : ι → Matrix (L1 W Eb) (L1 W Eb) ℂ) (T : Finset W) (i : Fin 7) :
    colK u u' (∑ g ∈ t, N g) T i = ∑ g ∈ t, colK u u' (N g) T i := by
  ext x x'
  simp only [colK, dslice, of_apply, Matrix.sum_apply]

omit [DecidableEq W] in
/-- **An operator on the blocks of no wire is a multiple of the identity.** -/
theorem eq_smul_one_of_isBlockLocal_empty {Lb E : Type} [DecidableEq Lb]
    [DecidableEq E] {M : Matrix ((W → Lb) × (W → E)) ((W → Lb) × (W → E)) ℂ}
    (h : IsBlockLocal M ∅) : ∃ c : ℂ, M = c • 1 := by
  obtain ⟨c, hc⟩ := Matrix.IsSupportedOn.exists_eq_smul_one_of_empty h
  refine ⟨c, ?_⟩
  have hM : M = (regroupOp M).submatrix (BlockCode.pairEquiv W Lb E).symm
      (BlockCode.pairEquiv W Lb E).symm := by
    rw [regroupOp, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [hM, hc]
  ext x y
  simp [Matrix.one_apply, (BlockCode.pairEquiv W Lb E).symm.injective.eq_iff]

/-- **Locations on no block change the data slices by scalars**: if the locations from `m0` to
`N` act on no block, the data slices of the chain of the first `m` locations, `m0 ≤ m ≤ N`,
lie in every subspace containing those of the first `m0`. -/
theorem dslice_chain_mem_of_idle
    (P : Submodule ℂ (Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ))
    (f : ℕ → KFam (L1 W Eb)) (a0 m0 N : ℕ)
    (hf : ∀ l, m0 ≤ l → l < N → ∀ k, IsBlockLocal ((f (a0 + l)).op k) ∅)
    (h0 : ∀ p (u u' : W → EnvE2 Eb), dslice u u' ((KFam.chain f a0 m0).op p) ∈ P) :
    ∀ m, m0 ≤ m → m ≤ N → ∀ p (u u' : W → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ P := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => h0
  | succ m hm ih =>
    intro hmN p u u'
    obtain ⟨c, hc⟩ := eq_smul_one_of_isBlockLocal_empty (hf m hm (by omega) p.2)
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ P
    rw [hc, Matrix.smul_mul, Matrix.one_mul]
    exact P.smul_mem c (ih (by omega) p.1 u u')

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of a transversal location**: its seven columns, then locations on no wire. -/
theorem gad_eq_cols {k : WLoc W}
    (hk : gadL k = (List.finRange 7).map fun i => k.map (col i)) :
    (∀ i : Fin 7, (mfGad W).gad k i.val = k.map (col i)) ∧
      ∀ l, 7 ≤ l → (mfGad W).gad k l = WLoc.idle ∅ := by
  refine ⟨fun i => ?_, fun l hl => ?_⟩
  · change (gadL k).getD i.val (WLoc.idle ∅) = _
    rw [hk, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    rfl
  · change (gadL k).getD l (WLoc.idle ∅) = _
    rw [hk]
    exact List.getD_eq_default _ _ (by simpa using hl)

/-- **The gadget of a location performed column by column is correct with at most one fault**
(Gottesman, Section 15.3.1 with Theorem 10.1): the gadget of `k` consists of the locations `g i`
on the columns `i` of the blocks `S` of `k`, followed by locations on no wire, and the Kraus
operators of `g i` are the column gates `G i a`. If every transversal operator on `S` whose
columns off a set `Fs` of at most `s` columns are combinations of the column gates satisfies the
gadget properties for the ideal channel of `k`, in the codes of the data wires, then the gadget
of `k` is correct. The values `bit'` are those of the wires of `S`. -/
theorem gadOK_of_columns {bit bit' : W → Bool} {k : WLoc W} {S : Finset W} (hS : k.supp = S)
    (hbit : ∀ w ∈ S, bit w = bit' w) {g : Fin 7 → WLoc (W × ECQ2)}
    (hcol : ∀ i : Fin 7, (mfGad W).gad k i.val = g i) (hg : ∀ i, (g i).supp = S.map (col i))
    (hpad : ∀ l, 7 ≤ l → (mfGad W).gad k l = WLoc.idle ∅)
    (G : ∀ i, (g i).fam.idx → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (hG : ∀ i a, (g i).fam.op a = liftI (colι S i) (G i a))
    (hpart : ∀ (Fs : Finset (Fin 7)) (s : ℕ), Fs.card ≤ s →
      ∀ Wc : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ,
        (∀ i, i ∉ Fs → Wc i ∈ Submodule.span ℂ (Set.range (G i))) →
        BlockCode.IsGaCoh (dCode bit') 1 S k.fam (placeOn (X := fun _ => Fin 7 → F2) S
          (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) s)
    (hone : IsEmpty W →
      (1 : Matrix (W → F2) (W → F2) ℂ) ∈ Submodule.span ℂ (Set.range k.fam.op)) :
    GadOK bit k := by
  intro Eb _ _ e f a0 F hloc hid
  rw [hS]
  have hM : 7 ≤ (mfGad W).M := by
    change 7 ≤ vList.length + 112
    omega
  generalize (mfGad W).M = N at hM hloc hid ⊢
  intro p
  refine BlockCode.IsGaCoh.of_eqOn (Q' := envCodes mfCode.code bit' e) ?_ fun w hw => by
    unfold envCodes
    rw [hbit w hw]
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w₀⟩⟩
  · exact (isGaCoh_of_isEmpty _ _ _ _ _).of_spanLE fun _ => hone hW
  set Fs : Finset (Fin 7) := univ.filter fun i : Fin 7 => i.val ∈ F
  have hFs : Fs.card ≤ F.card := card_le_card_of_injOn (fun i => i.val)
    (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ h => Fin.ext h)
  have hsub : ∀ (i : Fin 7) x, IsBlockLocal ((f (a0 + i.val)).op x) (S ×ˢ {dq i}) := by
    intro i x
    have h := hloc i.val (by omega) x
    rw [hcol i, hg i] at h
    refine Matrix.IsSupportedOn.mono h fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
    exact mem_product.2 ⟨hw, mem_singleton_self _⟩
  have hidle : ∀ l, 7 ≤ l → l < N + 1 → ∀ x, IsBlockLocal ((f (a0 + l)).op x) ∅ := by
    intro l hl hlN x
    have h := hloc l (by omega) x
    rwa [hpad l hl] at h
  set φ := fun Wc : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ =>
    placeOn (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)
  set Good := fun i Kc => Kc ∈ Submodule.span ℂ (Set.range (G i))
  have hmem : ∀ u u' : W → EnvE2 Eb, dslice u u' ((KFam.chain f a0 (N + 1)).op p) ∈
      Submodule.span ℂ (partCols φ Good Fs 7) := by
    refine dslice_chain_mem_of_idle _ f a0 7 (N + 1) hidle (KFam.chain_slices_mem dslice
      dslice_mul f a0 (Col := oneCol φ Good Fs) (fun u u' => ?_)
      (oneCol_mul_partCols (placeOn_transversalOp_mul S) Good Fs) (fun i x u u' => ?_) 7 le_rfl)
      _ (by omega) le_rfl p
    · rw [dslice_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (one_mem_partCols (placeOn_transversalOp_one S) Good Fs))
    · refine Submodule.subset_span ⟨_, ?_, dslice_eq_column (hsub i x) u u'⟩
      by_cases hi : i ∈ Fs
      · exact Or.inl hi
      · have h := hid i.val (by omega) fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
        rw [hcol i] at h
        obtain ⟨A, hA⟩ := h x
        refine Or.inr ?_
        rw [hA, colK_sum]
        refine Submodule.sum_mem _ fun a _ => ?_
        classical
        rw [hG i a, colK_ideal]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hC := DepthOne.isBlockLocal_chain (T := S ×ˢ univ) f a0 (N + 1) (fun l hl x => by
    rcases lt_or_ge l 7 with h7 | h7
    · exact Matrix.IsSupportedOn.mono (hsub ⟨l, h7⟩ x)
        (product_subset_product_right (subset_univ _))
    · exact Matrix.IsSupportedOn.mono (hidle l h7 hl x) (Finset.empty_subset _)) _ le_rfl p
  generalize (KFam.chain f a0 (N + 1)).op p = C at hmem hC ⊢
  refine isGaCoh_of_reindex
    (Q₀ := fun w => (dCode bit' w).envExt (EnvE2 Eb) (wk0, fun x => e (w₀, x))) (blkEquiv2 Eb)
    (Equiv.prodAssoc (MemTower.κS → F2) WSb (ECQ2 → Eb)) (codeE_D _ e _) (codeE_filt _ e _) ?_
  refine isGaCoh_envExt_of_slices _ (isSupportedOn_submatrix_piCongr
    (isSupportedOn_gOp hC fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)) fun u u' => ?_
  change BlockCode.IsGaCoh _ 1 S _ (dslice u u' C) F.card
  refine isGaCoh_of_mem_span (P := partCols φ Good Fs 7) ?_ (hmem u u')
  rintro _ ⟨Wc, -, hW, rfl⟩
  exact hpart Fs _ hFs Wc fun i hi => hW i i.isLt hi

end Slices

end MFGad

end HilbertMB
