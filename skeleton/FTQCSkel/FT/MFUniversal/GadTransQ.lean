/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryColumns
import FTQCSkel.FT.MFUniversal.GadSpec

/-!
# The transversal gates on qubits are correct (Section 15.3.1)

The gadgets of `idle`, `cnot` and `had` act column by column on the data wires. A fault in the
column `i` leaves an error on the qubit `i` of the blocks of the location; the 7-qubit code
corrects one error, and `CNOT` and `H` are transversal for it (Gottesman, Section 13.1).

## The argument

The blocks of the location carry the Steane code (`BlockCode.IsGaCoh.of_eqOn`: the other
blocks do not matter), which is the code `sCodeF` of the data wires with the workspace and the
environments in the syndrome register (`MFGad.codeE_qubit_D`, `MFGad.codeE_qubit_filt`,
`BlockCode.IsGaMB.isGaCoh_reindex`). Sliced between configurations of the workspaces and the
environments, the seven columns of the gadget are transversal operators with one nontrivial
column, the column gate if the column is not faulty (`MFGad.dslice_mem_colG`,
`MFGad.dslice_chain_mem_partG`); the padding locations act on no block and only multiply the
slices by scalars (`MFGad.dslice_chain_mem_pad`). The transversal gadgets satisfy the
multi-block GPP and GCP by Proposition 11.1 (`MemTower.isGaMB_of_mem_span_partG`), which gives
the gadget properties for the logical gate (`MFGad.gadOK_of_cols`).

## Main statements

* `MFGad.gadOK_of_cols`: the gadget of a transversal location of qubits is correct.
* `MFGad.gadOK_idle`, `MFGad.gadOK_cnot`, `MFGad.gadOK_had`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18, Proposition 11.1, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-! ### Gadget properties for blocks with different codes -/

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]

/-- **Decoding an operator on the blocks of `S` sees only the codes of the blocks of `S`.** -/
theorem fDec_conj_eq_of_eqOn {Q Q' : B → BlockCode Y Lb Rb} {S : Finset B}
    (hQ : ∀ b ∈ S, Q b = Q' b) {op : Matrix (B → Y) (B → Y) ℂ}
    (hop : Matrix.IsSupportedOn (X := fun _ : B => Y) op S) :
    fDec Q * op * (fDec Q)ᴴ = fDec Q' * op * (fDec Q')ᴴ := by
  obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 hop
  rw [fDec_conj, fDec_conj, piKron_D_placeOn_conj, piKron_D_placeOn_conj]
  have h : (fun c : {c // c ∈ S} => (Q c.val).D) = fun c => (Q' c.val).D :=
    funext fun c => by rw [hQ c.val c.property]
  rw [h]

/-- **The filters of the blocks of `S` see only the codes of the blocks of `S`.** -/
theorem fFilt_eq_of_eqOn {Q Q' : B → BlockCode Y Lb Rb} {S : Finset B}
    (hQ : ∀ b ∈ S, Q b = Q' b) (r : B → ℕ) : fFilt Q S r = fFilt Q' S r := by
  unfold fFilt
  congr 1
  funext b
  split_ifs with hb
  · rw [hQ b hb]
  · rfl

/-- **A gadget correct up to the labels stays so when the codes change off its blocks.** -/
theorem IsGaCoh.of_eqOn {Q Q' : B → BlockCode Y Lb Rb} {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : IsGaCoh Q' t S G op s)
    (hQ : ∀ b ∈ S, Q b = Q' b) : IsGaCoh Q t S G op s := by
  have hD := fDec_conj_eq_of_eqOn hQ h.supp
  refine ⟨h.supp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hD, fFilt_eq_of_eqOn hQ, fFilt_eq_of_eqOn hQ]
    exact h.gpp r hr
  · rw [hD, fFilt_eq_of_eqOn hQ]
    exact h.gcp r hr

/-- **The gadget properties for one code, read through bijections of the registers**: if every
code `Q b` is the code `Q₀` with its physical register relabelled by `β` and its syndrome
register by `α`, the multi-block GPP and GCP of `Q₀` give those of the codes `Q b`. -/
theorem IsGaMB.isGaCoh_reindex {Y₀ R₀ : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype R₀]
    [DecidableEq R₀] {Q₀ : BlockCode Y₀ Lb R₀} {Q : B → BlockCode Y Lb Rb} (β : Y₀ ≃ Y)
    (α : Rb ≃ R₀) (hD : ∀ b, (Q b).D = Q₀.D.submatrix (Prod.map id α) β.symm)
    (hF : ∀ b r, (Q b).filt r = (Q₀.filt r).submatrix α α) {t : ℕ} {S : Finset B}
    {U : Matrix (B → Lb) (B → Lb) ℂ} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ}
    (h : Q₀.IsGaMB t S U
      (op.submatrix (Equiv.piCongrRight fun _ => β) (Equiv.piCongrRight fun _ => β)) s) :
    IsGaCoh Q t S (KFam.unitFam U) op s := by
  set E : (B → Lb) × (B → Rb) ≃ (B → Lb) × (B → R₀) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => α)
  set Fb : (B → Y₀) ≃ (B → Y) := Equiv.piCongrRight fun _ => β
  have hdec : fDec Q = (Q₀.gDec B).submatrix E Fb.symm := by
    ext ⟨x, ρ⟩ τ
    simp only [fDec, gDec, submatrix_apply, piKron_apply, hD]
    rfl
  have hconj : fDec Q * op * (fDec Q)ᴴ =
      (Q₀.gDec B * op.submatrix Fb Fb * (Q₀.gDec B)ᴴ).submatrix E E := by
    have hop : op = (op.submatrix Fb Fb).submatrix Fb.symm Fb.symm := by
      rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rw [hdec, conjTranspose_submatrix]
    conv_lhs => rw [hop]
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have hfilt : ∀ r, (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q₀.gFilt S r).submatrix E E := by
    intro r
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp only [kroneckerMap_apply, submatrix_apply, fFilt, gFilt, piKron_apply]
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
    refine ⟨fun _ => A.submatrix (Equiv.piCongrRight fun _ => α)
      (Equiv.piCongrRight fun _ => α), ?_⟩
    rw [hconj, hfilt, submatrix_mul_equiv, hA]
    change _ = ∑ _ : Unit, U ⊗ₖ _
    rw [Fintype.sum_unique]
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    rfl

/-- **On no block, every operator is correct up to the labels for the identity.** -/
theorem IsGaCoh.of_isEmpty [IsEmpty B] (Q : B → BlockCode Y Lb Rb) (t : ℕ) (S : Finset B)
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

end BlockCode

namespace MFGad

open CompiledEC
open MemTower (partG colG one_mem_partG colG_mul_partG isGaMB_of_mem_span_partG isGaMB_sCodeF
  eFQ sCodeF)

/-! ### Data slices of transversal gadgets with padding -/

section Slices

variable {B Eb : Type} [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb]

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
/-- The data slices of a multiple of an operator are the multiples of its data slices. -/
theorem dslice_smul (u u' : B → EnvE2 Eb) (c : ℂ) (M : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    dslice u u' (c • M) = c • dslice u u' M :=
  rfl

omit [DecidableEq B] in
/-- **An operator acting on the blocks of no wire is a multiple of the identity.** -/
theorem exists_eq_smul_one_of_isBlockLocal_empty {Lb E : Type} [DecidableEq Lb]
    [DecidableEq E] {M : Matrix ((B → Lb) × (B → E)) ((B → Lb) × (B → E)) ℂ}
    (h : IsBlockLocal M ∅) : ∃ c : ℂ, M = c • 1 := by
  obtain ⟨c, hc⟩ := Matrix.IsSupportedOn.exists_eq_smul_one_of_empty h
  refine ⟨c, ?_⟩
  have hM : M = (regroupOp M).submatrix (BlockCode.pairEquiv B Lb E).symm
      (BlockCode.pairEquiv B Lb E).symm := by
    rw [regroupOp, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [hM, hc]
  ext x y
  simp [Matrix.one_apply, (BlockCode.pairEquiv B Lb E).symm.injective.eq_iff]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The data slices of a location of the column `i` of a transversal gadget** are column
operators: anything if the location is faulty, the column gate `V i` if it is ideal. -/
theorem dslice_mem_colG (S : Finset B)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (i : Fin 7) {M : Matrix (L1 B Eb) (L1 B Eb) ℂ} (hM : IsBlockLocal M (S ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ A, M = liftI (colι S i) (V i) ⊗ₖ A) (u u' : B → EnvE2 Eb) :
    dslice u u' M ∈ Submodule.span ℂ (colG S V Fs i) := by
  rw [dslice_eq_column hM]
  by_cases hi : i ∈ Fs
  · exact Submodule.subset_span ⟨_, Or.inl hi, rfl⟩
  · obtain ⟨A, rfl⟩ := hid hi
    rw [colK_ideal, placeOn_update_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Or.inr rfl, rfl⟩)

/-- **The data slices of the first `m ≤ 7` locations of a transversal gadget** lie in the span
of the partial transversal gadgets with the column gates `V` (the analogue of
`CompiledEC.dslice_chain_mem` for arbitrary column gates). -/
theorem dslice_chain_mem_partG (S : Finset B)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (f : ℕ → KFam (L1 B Eb)) (a0 : ℕ) (hf : ∀ (i : Fin 7) k (u u' : B → EnvE2 Eb),
      dslice u u' ((f (a0 + i.val)).op k) ∈ Submodule.span ℂ (colG S V Fs i)) :
    ∀ m ≤ 7, ∀ p (u u' : B → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (partG S V Fs m)
  | 0, _, _, u, u' => by
    change dslice u u' 1 ∈ _
    rw [dslice_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_partG S V Fs))
  | m + 1, hm, p, u, u' => by
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ _
    rw [dslice_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have h := Submodule.mul_mem_mul (hf ⟨m, by omega⟩ p.2 u u'')
      (dslice_chain_mem_partG S V Fs f a0 hf m (by omega) p.1 u'' u')
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (colG_mul_partG S V Fs ⟨m, by omega⟩) h

/-- **Locations on no block change the data slices by scalars**: if the locations from `m0` to
`N` act on no block, the data slices of the chain of the first `m` locations, `m0 ≤ m ≤ N`,
lie in every subspace containing those of the first `m0`. -/
theorem dslice_chain_mem_pad (P : Submodule ℂ (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ))
    (f : ℕ → KFam (L1 B Eb)) (a0 m0 N : ℕ)
    (hf : ∀ l, m0 ≤ l → l < N → ∀ k, IsBlockLocal ((f (a0 + l)).op k) ∅)
    (h0 : ∀ p (u u' : B → EnvE2 Eb), dslice u u' ((KFam.chain f a0 m0).op p) ∈ P) :
    ∀ m, m0 ≤ m → m ≤ N → ∀ p (u u' : B → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ P := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => h0
  | succ m hm ih =>
    intro hmN p u u'
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_isBlockLocal_empty (hf m hm (by omega) p.2)
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ P
    rw [hc, Matrix.smul_mul, Matrix.one_mul, dslice_smul]
    exact P.smul_mem c (ih (by omega) p.1 u u')

end Slices

/-! ### The code of a qubit block with its environments -/

section Codes

variable {W : Type} {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The decoder of a qubit block with its environments**, as the decoder of the Steane code
with the workspace and the environments in the syndrome register. -/
theorem codeE_qubit_D (e : W × ECQ2 → Eb) (e₀ : EnvE2 Eb) (w : W) :
    (mfCode.codeE (fun _ => false) e w).D =
      (sCodeF.envExt (EnvE2 Eb) e₀).D.submatrix
        (Prod.map id (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)))
        (blkEquiv2 Eb).symm := by
  ext ⟨l, ⟨s, wk⟩, env⟩ ⟨y, env'⟩
  have hb : (blkEquiv2 Eb).symm (y, env') =
      ((wkEquiv.symm y).1, ((wkEquiv.symm y).2, env')) := rfl
  simp only [WCode.codeE, mfCode, mfCodeOf, BlockCode.envExt, BlockCode.onReg, submatrix_apply,
    kroneckerMap_apply, hb, Bool.false_eq_true, ↓reduceIte, Prod.map_apply, id_eq,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.coe_refl, Matrix.one_apply,
    Prod.mk.injEq]
  rw [mul_assoc, ite_zero_mul_ite_zero, one_mul]

/-- **The filters of a qubit block with its environments**, as the filters of the Steane code
with the workspace and the environments in the syndrome register. -/
theorem codeE_qubit_filt (e : W × ECQ2 → Eb) (e₀ : EnvE2 Eb) (w : W) (r : ℕ) :
    (mfCode.codeE (fun _ => false) e w).filt r =
      ((sCodeF.envExt (EnvE2 Eb) e₀).filt r).submatrix
        (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb))
        (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)) := by
  ext ⟨⟨s, wk⟩, env⟩ ⟨⟨s', wk'⟩, env'⟩
  simp only [WCode.codeE, mfCode, mfCodeOf, BlockCode.envExt, BlockCode.onReg, submatrix_apply,
    kroneckerMap_apply, Bool.false_eq_true, ↓reduceIte, Equiv.prodAssoc_apply, Matrix.one_apply,
    Prod.mk.injEq]
  rw [mul_assoc, ite_zero_mul_ite_zero, one_mul]

end Codes

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### Transversal gadgets of qubits -/

/-- **The gadget of a transversal location of qubits is correct with at most one fault**
(Gottesman, Section 15.3.1 with Proposition 11.1): if the gadget of the location `k` on qubits
is its seven columns `k.map (col i)` followed by locations on no wire, the Kraus operators of
the column `i` are the column gate `V i` placed on the wires `(w, dW i)`, `w ∈ k.supp`, and the
column gates implement the logical gate `US` of the Steane code, in the span of the Kraus
operators of the ideal channel of `k`, then the gadget of `k` is correct. -/
theorem gadOK_of_cols {bit : W → Bool} {k : WLoc W} (hbit : ∀ w ∈ k.supp, bit w = false)
    (hcol : ∀ i : Fin 7, (mfGad W).gad k i.val = k.map (col i))
    (hpad : ∀ l, 7 ≤ l → (mfGad W).gad k l = WLoc.idle ∅)
    (V : Fin 7 → Matrix ({c // c ∈ k.supp} → F2) ({c // c ∈ k.supp} → F2) ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hgate : ∀ (i : Fin 7) (a : (k.map (col i)).fam.idx),
      (k.map (col i)).fam.op a = liftI (colι k.supp i) (V i))
    {US : Matrix ({c // c ∈ k.supp} → Fin 1 → F2) ({c // c ∈ k.supp} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKron (fun _ : {c // c ∈ k.supp} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKron (fun _ : {c // c ∈ k.supp} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * US)
    (hlog : (Matrix.placeOn (X := fun _ => Fin 1 → F2) k.supp US).submatrix (eFQ W) (eFQ W) ∈
      Submodule.span ℂ (Set.range k.fam.op))
    (hone : IsEmpty W →
      (1 : Matrix (W → F2) (W → F2) ℂ) ∈ Submodule.span ℂ (Set.range k.fam.op)) :
    GadOK bit k := by
  intro Eb _ _ e f a0 F hloc hid
  have hM : 7 ≤ (mfGad W).M := by
    change 7 ≤ vList.length + 112
    omega
  generalize (mfGad W).M = N at hM hloc hid ⊢
  intro p
  refine BlockCode.IsGaCoh.of_eqOn (Q' := mfCode.codeE (fun _ => false) e) ?_ fun w hw => by
    unfold WCode.codeE
    rw [hbit w hw]
  rcases isEmpty_or_nonempty W with hW | ⟨⟨w₀⟩⟩
  · exact (BlockCode.IsGaCoh.of_isEmpty _ _ _ _ _).of_spanLE fun _ => hone hW
  set Fs : Finset (Fin 7) := univ.filter fun i : Fin 7 => i.val ∈ F
  have hFs : Fs.card ≤ F.card := card_le_card_of_injOn (fun i => i.val)
    (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ h => Fin.ext h)
  have hsub : ∀ l ≤ N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (k.supp ×ˢ univ) := by
    intro l hl x
    refine Matrix.IsSupportedOn.mono (hloc l hl x) fun y hy => ?_
    rcases lt_or_ge l 7 with h7 | h7
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 7, i.val = l := ⟨⟨l, h7⟩, rfl⟩
      rw [hcol i, WLoc.supp_map] at hy
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
      exact mem_product.2 ⟨hw, mem_univ _⟩
    · rw [hpad l h7] at hy
      exact absurd hy (Finset.notMem_empty y)
  have hmem : ∀ u u' : W → EnvE2 Eb, dslice u u' ((KFam.chain f a0 (N + 1)).op p) ∈
      Submodule.span ℂ (partG k.supp V Fs 7) := by
    refine dslice_chain_mem_pad _ f a0 7 (N + 1) (fun l hl hlM x => ?_)
      (dslice_chain_mem_partG k.supp V Fs f a0 (fun i x u u' => ?_) 7 le_rfl) _ (by omega)
      le_rfl p
    · have h := hloc l (by omega) x
      rwa [hpad l hl] at h
    · refine dslice_mem_colG k.supp V Fs i ?_ (fun hi => ?_) u u'
      · have h := hloc i.val (by omega) x
        rw [hcol i, WLoc.supp_map] at h
        refine Matrix.IsSupportedOn.mono h fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
        exact mem_product.2 ⟨hw, mem_singleton_self _⟩
      · have hiF : i.val ∉ F := fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
        have h := hid i.val (by omega) hiF
        rw [hcol i] at h
        obtain ⟨A, hA⟩ := h x
        refine ⟨∑ a, A a, ?_⟩
        rw [hA, HilbertExRec.kronecker_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [hgate i a]
  have hC := DepthOne.isBlockLocal_chain f a0 (N + 1)
    (fun l hl x => hsub l (by omega) x) _ le_rfl p
  generalize (KFam.chain f a0 (N + 1)).op p = C at hmem hC ⊢
  refine (BlockCode.IsGaMB.isGaCoh_reindex
    (Q₀ := sCodeF.envExt (EnvE2 Eb) (wk0, fun x => e (w₀, x))) (blkEquiv2 Eb)
    (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)) (codeE_qubit_D e _)
    (codeE_qubit_filt e _) ?_).of_spanLE fun _ => hlog
  refine BlockCode.isGaMB_envExt sCodeF _ (isSupportedOn_submatrix_piCongr
    (isSupportedOn_gOp hC fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)) fun u u' => ?_
  change sCodeF.IsGaMB 1 k.supp _ (dslice u u' C) F.card
  exact (isGaMB_sCodeF (isGaMB_of_mem_span_partG k.supp V hV hU Fs (hmem u u'))).mono hFs

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of a transversal location**: its seven columns, then locations on no wire. -/
theorem gad_eq_of_gadL {k : WLoc W}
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

/-- The projector on the value of no wire is the identity. -/
theorem projOn_empty (s : Lab (∅ : Finset W)) : projOn ∅ s = 1 := by
  ext σ τ
  have h : labOf ∅ σ = s := Subtype.ext (funext fun w =>
    ((labOf ∅ σ).property w (Finset.notMem_empty w)).trans
      (s.property w (Finset.notMem_empty w)).symm)
  simp only [projOn, diagonal_apply, h, ite_true, Matrix.one_apply]

/-- The single-qubit operator on a wire is the operator placed on that wire. -/
theorem on1_eq_place1 (q : W) (u : Matrix F2 F2 ℂ) : on1 q u = BlockCode.place1 q u := by
  ext σ τ
  rw [place1_apply]
  rfl

/-- The Kraus operator of a gate reading no wire is the gate. -/
theorem labFam_op_empty (U : Matrix (W → F2) (W → F2) ℂ) (s : Lab (∅ : Finset W)) :
    (labFam U ∅).op s = U := by
  change U * projOn ∅ s = U
  rw [projOn_empty, Matrix.mul_one]

/-- **The transversal wait of qubits is correct with at most one fault.** -/
theorem gadOK_idle {bit : W → Bool} (S : Finset W) (h : (WLoc.idle S).Ok bit) :
    GadOK bit (WLoc.idle S) := by
  obtain ⟨hcol, hpad⟩ := gad_eq_of_gadL (k := WLoc.idle S) rfl
  have h1 : (1 : Matrix (W → F2) (W → F2) ℂ) ∈
      Submodule.span ℂ (Set.range (WLoc.idle S).fam.op) :=
    Submodule.subset_span ⟨⟨0, fun _ _ => rfl⟩, by
      change 1 * projOn ∅ _ = 1
      rw [projOn_empty, Matrix.one_mul]⟩
  intro Eb _ _ e f a0 F hloc hid p
  refine (gadOK_of_cols (k := WLoc.idle S) (fun w hw => h w hw) hcol hpad (fun _ => 1)
    (fun _ => by rw [conjTranspose_one, Matrix.one_mul]) (fun i a => ?_) (US := 1)
    (by rw [QCode.transversalOp_one (X := fun _ : Fin 7 => F2), Matrix.one_mul, Matrix.mul_one])
    ?_ fun _ => h1) e f a0 F hloc hid p
  · exact (labFam_op_empty _ a).trans (liftI_one _).symm
  · rw [Matrix.placeOn_one, submatrix_one_equiv]
    exact h1

/-- **The transversal `CNOT` is correct with at most one fault** (Gottesman, Section 13.1). -/
theorem gadOK_cnot {bit : W → Bool} (a b : W) (h : (WLoc.cnot a b).Ok bit) :
    GadOK bit (WLoc.cnot a b) := by
  obtain ⟨hab, ha, hb⟩ := h
  obtain ⟨hcol, hpad⟩ := gad_eq_of_gadL (k := WLoc.cnot a b) rfl
  set a' : {c // c ∈ (WLoc.cnot a b).supp} := ⟨a, Stab.mem_pairBlocks_left a b⟩
  set b' : {c // c ∈ (WLoc.cnot a b).supp} := ⟨b, Stab.mem_pairBlocks_right a b⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  intro Eb _ _ e f a0 F hloc hid p
  refine (gadOK_of_cols (k := WLoc.cnot a b) (fun w hw => ?_) hcol hpad
    (fun _ => Stab.blkCX a' b' F2) (fun _ => Stab.blkCX_unitary PauliFrame.f2_add_self hab')
    (fun i x => ?_) (Stab.blkCX_mul_encoder DepthOne.sFrame DepthOne.sFrame_zbar
      DepthOne.sFrame_xbar DepthOne.sZero hab')
    (Submodule.subset_span ⟨⟨0, fun _ _ => rfl⟩, ?_⟩) fun _ => isEmptyElim a) e f a0 F hloc hid p
  · rcases mem_insert.1 hw with rfl | hw
    · exact ha
    · rw [mem_singleton.1 hw]
      exact hb
  · refine (labFam_op_empty _ x).trans ?_
    rw [← MemTower.QSpec.cxQ_eq_blkCX, MemEC.liftI_cxQ (colι_injective _ i)]
    rfl
  · exact (labFam_op_empty _ _).trans (MemTower.QSpec.cxL_submatrix hab).symm

/-- **The transversal Hadamard gate is correct with at most one fault** (Gottesman,
Section 13.1). -/
theorem gadOK_had {bit : W → Bool} (a : W) (h : (WLoc.had a).Ok bit) :
    GadOK bit (WLoc.had a) := by
  obtain ⟨hcol, hpad⟩ := gad_eq_of_gadL (k := WLoc.had a) rfl
  set c0 : {c // c ∈ (WLoc.had a).supp} := ⟨a, Finset.mem_singleton_self a⟩
  intro Eb _ _ e f a0 F hloc hid p
  refine (gadOK_of_cols (k := WLoc.had a) (fun w hw => by rw [mem_singleton.1 hw]; exact h)
    hcol hpad (fun _ => BlockCode.place1 c0 hadM)
    (fun _ => MemTower.unitary_place1 c0 MemTower.hadM_unitary)
    (fun i x => ?_) (MemTower.hU_single a hadM _ MemTower.hU_hadM)
    (Submodule.subset_span ⟨⟨0, fun _ _ => rfl⟩, ?_⟩) fun _ => isEmptyElim a) e f a0 F hloc hid p
  · refine (labFam_op_empty _ x).trans ?_
    rw [MemEC.liftI_place1 (colι_injective _ i), on1_eq_place1]
    rfl
  · refine (labFam_op_empty _ _).trans ?_
    change _ = (Matrix.placeOn (X := fun _ => Fin 1 → F2) ({a} : Finset W) (BlockCode.place1
      (⟨a, Finset.mem_singleton_self a⟩ : {c // c ∈ ({a} : Finset W)})
        (Clifford.hadamard 0))).submatrix (eFQ W) (eFQ W)
    rw [MemTower.placeOn_single, MemTower.place1_submatrix_eFQ,
      MemTower.hadamard_submatrix_eF, on1_eq_place1]

end MFGad

end HilbertMB
