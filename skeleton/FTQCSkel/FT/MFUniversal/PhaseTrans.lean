/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadSpec
import FTQCLean.FT.MFUniversal.GadTransB
import FTQCLean.FT.ExRec.HilbertMemoryColumns

/-!
# The transversal phase gate and its bitwise control are correct (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 288–289): a Clifford gate conditioned on a classical result is
performed transversally, the copy `i` of the repetition code of the result controlling the
gate on the qubit `i`. For the 7-qubit code the transversal phase gate is the inverse of the
logical one (Section 13.1), so the gadget of the power `S^j` of the phase gate, controlled by
at most one bit, is the power `S^{-j}` on every qubit of the block, the qubit `i` controlled
by the copy `i` of the bit.

## The argument

As for the controlled Pauli gates (`MFGad.gadOK_cpauli`), every column of the gadget applies to
the qubit `i` of the target the gate read from the copy `i` of the controls
(`MFGad.ctlGMat`). With at most one fault or one input error, all copies of the controls but one
carry the logical values, so a Kraus operator acts on the target as the power `S^{-j}` on the
seven qubits, read by the logical values, times an error on at most one qubit. The power
`S^{-j}` on the seven qubits is the logical `S^j` of the 7-qubit code (`MemTower.hU_phaseM`),
which corrects one error (`MFGad.isGaCoh_ctlGPart`).

## Main statements

* `MFGad.gadL_cphase`, `MFGad.mfGad_gad_cphase`: the locations of the gadget.
* `MFGad.isGaCoh_ctlGPart`: the transversal gadgets of a controlled single-qubit gate
  implemented transversally by the 7-qubit code are correct up to the labels.
* `MFGad.gadOK_cphase_ctl`: the gadget of a power of the phase gate, controlled by at most one
  bit, is correct with at most one fault.
* `MFGad.gadOK_phase`: the transversal phase gate is correct with at most one fault.
* `MFGad.gadOK_cphaseBit`: so is the phase gate controlled bitwise by a block of bits.
* `MFGad.gadOK_cphase`: both cases.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Section 13.1, Definitions 10.10, 10.11, 10.17,
10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of a power of the phase gate** (Gottesman, Sections 13.1, 15.3.1): the inverse
power on the qubit `i` of the block, controlled by the copy `i` of the bit, for every `i`. -/
theorem gadL_cphase (c : Option W) (q : W) (j : ZMod 4) :
    gadL (WLoc.cphase c q j) =
      (List.finRange 7).map fun i => WLoc.cphase (c.map (col i)) (q, dW i) (-j) :=
  rfl

omit [Fintype W] [DecidableEq W] in
/-- The location `l` of the gadget of a power of the phase gate, for `l < 7`: the inverse
power on the qubit `l` of the block, controlled by the copy `l` of the bit. -/
theorem mfGad_gad_cphase (c : Option W) (q : W) (j : ZMod 4) (l : Fin 7) :
    (mfGad W).gad (WLoc.cphase c q j) l = WLoc.cphase (c.map (col l)) (q, dW l) (-j) := by
  change (gadL (WLoc.cphase c q j)).getD l (WLoc.idle ∅) = _
  rw [gadL_cphase, List.getD_eq_getElem _ _ (by simp)]
  simp

/-! ### Controlled single-qubit gates on a column -/

section Ctl

/-- **The column operators of a controlled single-qubit gate**: on a column of the wires
`insert q S`, the gate `P s` on the target `q` for the values `s` of the controls `S`, with a
coefficient `κ s`. -/
noncomputable def ctlGMat (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ) (κ : Lab S → ℂ) :
    Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ :=
  Matrix.of fun σ' σ => if ∀ c, c ≠ ⟨q, mem_insert_self q S⟩ → σ' c = σ c then
    κ (colLab S q σ) * P (colLab S q σ) (σ' ⟨q, mem_insert_self q S⟩)
      (σ ⟨q, mem_insert_self q S⟩) else 0

/-- **The partial transversal gadgets of a controlled single-qubit gate**: transversal operators
on the wires `insert q S` whose columns from `m` on are the identity and whose good columns
before `m` are column operators of the gate. -/
def ctlGPart (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ) (Fs : Finset (Fin 7)) (m : ℕ) :
    Set (Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ) :=
  {M | ∃ Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ,
    (∀ i : Fin 7, m ≤ i.val → Wc i = 1) ∧
    (∀ i : Fin 7, i.val < m → i ∉ Fs → ∃ κ, Wc i = ctlGMat S q P κ) ∧
      M = placeOn (X := fun _ => Fin 7 → F2) (insert q S)
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)}

/-- **A column operator of a controlled gate as an operator on the target**: the gate read by
the input values of the controls, if the controls are unchanged. -/
theorem colAt_ctlGMat {S : Finset W} {q : W} (hq : q ∉ S) (P : Lab S → Matrix F2 F2 ℂ)
    (κ : Lab S → ℂ) (z' z : W → F2) :
    colAt S q (ctlGMat S q P κ) z' z =
      (if ∀ w ∈ S, z' w = z w then κ (labOf S z) else 0) • P (labOf S z) := by
  have hlab : ∀ t, colLab S q (fun c => if c.val = q then t else z c.val) = labOf S z := by
    intro t
    refine labOf_eq_labOf_iff.2 fun w hw => ?_
    have hwq : w ≠ q := fun h => hq (h ▸ hw)
    simp only [mem_insert_of_mem hw, ↓reduceDIte, hwq, ↓reduceIte]
  have hagree : ∀ t' t, (∀ c : {c // c ∈ insert q S}, c ≠ ⟨q, mem_insert_self q S⟩ →
      (if c.val = q then t' else z' c.val) = if c.val = q then t else z c.val) ↔
      ∀ w ∈ S, z' w = z w := by
    intro t' t
    constructor
    · intro h w hw
      have hwq : w ≠ q := fun h => hq (h ▸ hw)
      have := h ⟨w, mem_insert_of_mem hw⟩ fun e => hwq (congrArg Subtype.val e)
      simpa [hwq] using this
    · intro h c hc
      have hcq : c.val ≠ q := fun e => hc (Subtype.ext e)
      have hcS : c.val ∈ S := (mem_insert.1 c.property).resolve_left hcq
      simp only [hcq, ↓reduceIte]
      exact h _ hcS
  ext t' t
  simp only [colAt, ctlGMat, of_apply, hlab, hagree]
  split_ifs <;> simp

/-- **The controls of a nonzero entry of a transversal controlled gadget**: between words of the
repetition code whose input copies of the controls have at most `r w` errors, the output copies
of the controls have at most `r w + s` errors and keep the logical values. -/
theorem ctlGPart_controls {S : Finset W} {q : W} (hq : q ∉ S) (P : Lab S → Matrix F2 F2 ℂ)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ}
    {κ : Fin 7 → Lab S → ℂ} (hκ : ∀ i, i ∉ Fs → Wc i = ctlGMat S q P (κ i)) {r : W → ℕ}
    (hr : ∑ w ∈ insert q S, r w + s ≤ 1) (u' u : (W → F2) × (W → MemTower.κS → F2))
    (hu : ∀ w ∈ S, repWt (synE.symm (u.2 w)) ≤ r w)
    (hN : sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) (repWords u') (repWords u) ≠ 0) :
    ∀ w ∈ S, repWt (synE.symm (u'.2 w)) ≤ r w + s ∧ u'.1 w = u.1 w := by
  have hrT : ∑ w ∈ insert q S, r w = r q + ∑ w ∈ S, r w := sum_insert hq
  have hrS : ∀ w ∈ S, r w ≤ ∑ v ∈ S, r v := fun w hw =>
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  intro w hw
  rw [sliceAt_placeOn] at hN
  have hcol : ∀ i, i ∉ Fs → repWords u' w i = repWords u w i := by
    intro i hi
    by_contra hne
    have h : piKron (fun i => colAt S q (Wc i) (fun w => repWords u' w i)
        (fun w => repWords u w i)) = 0 := by
      ext x y
      rw [piKron_apply, Matrix.zero_apply]
      refine prod_eq_zero (mem_univ i) ?_
      rw [hκ i hi, colAt_ctlGMat hq, ite_eq_right fun hall => hne (hall w hw), zero_smul]
      rfl
    exact hN (by rw [h, smul_zero])
  have hrw : r w ≤ 1 := by have := hrS w hw; omega
  obtain ⟨hm, hsy⟩ := maj7_syn7_repEq_symm (u.1 w, u.2 w)
  obtain ⟨Fw, hFw, hFw'⟩ := exists_bad_of_repWt (d := repWords u w) hrw
    (by rw [repWords, hsy]; exact hu w hw)
  have hagree : ∀ i, i ∉ Fw ∪ Fs → repWords u' w i = u.1 w := by
    intro i hi
    rw [hcol i fun h => hi (mem_union_right _ h), hFw' i fun h => hi (mem_union_left _ h)]
    exact hm
  have hcard : (Fw ∪ Fs).card ≤ r w + s := (card_union_le _ _).trans (by omega)
  have hcard1 : (Fw ∪ Fs).card ≤ 1 := by
    have := hrS w hw
    omega
  obtain ⟨h1, h2⟩ := repWt_maj7_of_agree hcard1 hagree
  obtain ⟨hm', hsy'⟩ := maj7_syn7_repEq_symm (u'.1 w, u'.2 w)
  refine ⟨?_, ?_⟩
  · rw [← hsy']
    exact h1.trans hcard
  · exact hm'.symm.trans h2

/-- **The target of a transversal controlled gadget**: if the column gates `P l` implement the
logical gates `PL l` of the Steane code transversally, then between words of the repetition code
on the controls whose input copies have at most `r w` errors, the gadget acts on the target as
the logical gate read by the logical values of the controls, with at most `∑ r + s` faults on
the target. -/
theorem ctlGPart_isGab {S : Finset W} {q : W} (hq : q ∉ S) {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ l, (P l)ᴴ * P l = 1) {PL : Lab S → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hU : ∀ l, piKron (fun _ : Fin 7 => P l) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * PL l)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ}
    {κ : Fin 7 → Lab S → ℂ} (hκ : ∀ i, i ∉ Fs → Wc i = ctlGMat S q P (κ i)) {r : W → ℕ}
    (hr : ∑ w ∈ insert q S, r w + s ≤ 1) (u' u : (W → F2) × (W → MemTower.κS → F2))
    (hu : ∀ w ∈ S, repWt (synE.symm (u.2 w)) ≤ r w) :
    ∃ s', r q + s' ≤ ∑ w ∈ insert q S, r w + s ∧
      MemTower.sCodeF.IsGab 1 ((PL (labOf S u.1)).submatrix MemTower.eF MemTower.eF)
        (sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
          (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) (repWords u') (repWords u)) s' := by
  have hrT : ∑ w ∈ insert q S, r w = r q + ∑ w ∈ S, r w := sum_insert hq
  have hrS : ∀ w ∈ S, r w ≤ ∑ v ∈ S, r v := fun w hw =>
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  set l := labOf S u.1 with hl
  set Pm := P l with hPm
  have hbad : ∀ w, ∃ Fw : Finset (Fin 7), w ∈ S →
      Fw.card ≤ r w ∧ ∀ i, i ∉ Fw → repWords u w i = u.1 w := by
    intro w
    by_cases hw : w ∈ S
    · have hrw : r w ≤ 1 := by have := hrS w hw; omega
      obtain ⟨hm, hsy⟩ := maj7_syn7_repEq_symm (u.1 w, u.2 w)
      obtain ⟨Fw, h1, h2⟩ := exists_bad_of_repWt (d := repWords u w) hrw
        (by rw [repWords, hsy]; exact hu w hw)
      exact ⟨Fw, fun _ => ⟨h1, fun i hi => (h2 i hi).trans hm⟩⟩
    · exact ⟨∅, fun h => absurd h hw⟩
  choose Fw hFw using hbad
  set R := Fs ∪ S.biUnion Fw with hR
  refine ⟨R.card, ?_, ?_⟩
  · have h1 : R.card ≤ Fs.card + (S.biUnion Fw).card := card_union_le _ _
    have h2 : (S.biUnion Fw).card ≤ ∑ w ∈ S, r w :=
      card_biUnion_le.trans (sum_le_sum fun w hw => (hFw w hw).1)
    omega
  set Kc := fun i => colAt S q (Wc i) (fun w => repWords u' w i) (fun w => repWords u w i)
    with hKc
  have hlab : ∀ i, i ∉ S.biUnion Fw → labOf S (fun w => repWords u w i) = l := fun i hi =>
    labOf_eq_labOf_iff.2 fun w hw => (hFw w hw).2 i fun h => hi (mem_biUnion.2 ⟨w, hw, h⟩)
  have hc : ∀ i, ∃ c : ℂ, i ∉ R → Kc i * Pmᴴ = c • 1 := by
    intro i
    by_cases hi : i ∈ R
    · exact ⟨0, fun h => absurd hi h⟩
    · have hiF : i ∉ Fs := fun h => hi (mem_union_left _ h)
      have hiB : i ∉ S.biUnion Fw := fun h => hi (mem_union_right _ h)
      refine ⟨if ∀ w ∈ S, repWords u' w i = repWords u w i then κ i l else 0, fun _ => ?_⟩
      rw [hKc]
      simp only
      rw [hκ i hiF, colAt_ctlGMat hq, hlab i hiB, Matrix.smul_mul, mul_eq_one_comm.1 (hP l)]
  choose c hc using hc
  set Ef := (if ∀ v ∉ insert q S, repWords u' v = repWords u v then (1 : ℂ) else 0) •
    piKron (fun i => Kc i * Pmᴴ) with hEf
  have hEq : sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) (repWords u') (repWords u) =
      Ef * FT.transversal1 (fun _ : Fin 7 => Pm) := by
    rw [sliceAt_placeOn, hEf, Matrix.smul_mul, FT.transversal1, piKron_mul]
    congr 2
    funext i
    rw [Matrix.mul_assoc, hP l, Matrix.mul_one]
  have hE : Ef ∈ siteErrors (fun _ : Fin 7 => F2) R.card := by
    refine Submodule.smul_mem _ _ ?_
    have h : piKron (fun i => Kc i * Pmᴴ) =
        (∏ i, if i ∈ R then 1 else c i) •
          piKron (fun i => if i ∈ R then Kc i * Pmᴴ else 1) := by
      rw [← Matrix.piKron_smul]
      congr 1
      funext i
      split_ifs with hi
      · rw [one_smul]
      · rw [hc i hi]
    rw [h]
    exact Submodule.smul_mem _ _ ((Matrix.isSupportedOn_piKron_ite R _).mem_siteErrors le_rfl)
  rw [hEq]
  have hga := Gadget.siteErrors_mul_transversal1_isGa DepthOne.sZero
    DepthOne.sFrame_isMinWeight (t := 1) Steane713.distGE_code (u := fun _ => Pm)
    (fun _ => Matrix.mem_unitaryGroup_iff'.2 (hP l)) (hU l) hE
  exact isGab_sCodeF (Stab.isGab_of_isGa hga)

/-- **The transversal controlled gadgets are correct** in the codes of the data wires (the
Steane code on the target `q`, the repetition code on the other blocks), for the ideal channel
reading the controls and applying the logical gate `P₀ s` to the target: every copy of the
controls but `∑ r` of them carries the logical values, so a Kraus operator acts on the target as
the logical gate read by the logical values, times an error on at most `∑ r + s` qubits. The
entry `t l` to `0` of every logical gate is `1`. -/
theorem isGaCoh_ctlGPart {S : Finset W} {q : W} (hq : q ∉ S) {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ l, (P l)ᴴ * P l = 1) {PL : Lab S → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hU : ∀ l, piKron (fun _ : Fin 7 => P l) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * PL l)
    {P₀ : Lab S → Matrix F2 F2 ℂ} (hP₀ : ∀ l, (PL l).submatrix MemTower.eF MemTower.eF = P₀ l)
    (t : Lab S → F2) (ht : ∀ l, P₀ l (t l) 0 = 1)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {M : Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ} (hM : M ∈ ctlGPart S q P Fs 7) :
    BlockCode.IsGaCoh (dCode fun w => decide (w ≠ q)) 1 (insert q S) (labFam (ctl1 S q P₀) S)
      M s := by
  classical
  obtain ⟨Wc, -, hWc, rfl⟩ := hM
  set Q := dCode fun w => decide (w ≠ q) with hQ
  have hQw : ∀ w, w ≠ q → Q w = repCode := fun w hw => by simp [hQ, dCode, hw]
  have hQq : Q q = MemTower.sCodeF := by simp [hQ, dCode]
  set Op := placeOn (X := fun _ => Fin 7 → F2) (insert q S)
    (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc) with hOp
  have hsupp : Matrix.IsSupportedOn (X := fun _ : W => Fin 7 → F2) Op (insert q S) :=
    isSupportedOn_placeOn _ _
  set X := BlockCode.fDec Q * Op * (BlockCode.fDec Q)ᴴ with hXdef
  have hXloc : IsBlockLocal X (insert q S) := BlockCode.isBlockLocal_fDec_conj Q hsupp
  have hX : ∀ u' u, X u' u = (MemTower.sCodeF.D * sliceAt q Op (repWords u') (repWords u) *
      MemTower.sCodeF.Dᴴ) (u'.1 q, u'.2 q) (u.1 q, u.2 q) := by
    intro u' u
    rw [hXdef, fDec_conj_apply Q q (fun _ x => repEq.symm x)
      (fun w hw x y => by rw [hQw w hw]; exact repCode_D_apply x y) Op u' u, hQq]
    rfl
  have hκ : ∀ i, ∃ κ : Lab S → ℂ, i ∉ Fs → Wc i = ctlGMat S q P κ := by
    intro i
    by_cases hi : i ∈ Fs
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨κ, h⟩ := hWc i i.isLt hi
      exact ⟨κ, fun _ => h⟩
  choose κ hκ using hκ
  set Pd : W → ℕ → F2 × (MemTower.κS → F2) → Prop := fun w m x =>
    (w = q → ∃ E : Pauli (Fin 7), E.weight ≤ m ∧ Pauli.syndrome DepthOne.sFrame.gen E = x.2) ∧
      (w ≠ q → repWt (synE.symm x.2) ≤ m) with hPdef
  have hPd : ∀ w ∈ insert q S, ∀ m, (1 : Matrix F2 F2 ℂ) ⊗ₖ (Q w).filt m =
      diagonal fun x => if Pd w m x then 1 else 0 := by
    intro w _ m
    by_cases hw : w = q
    · rw [hw, hQq, one_kronecker_sCodeF_filt]
      refine congrArg diagonal (funext fun x => if_congr ?_ rfl rfl)
      exact ⟨fun h => ⟨fun _ => h, fun h' => absurd rfl h'⟩, fun h => h.1 rfl⟩
    · rw [hQw w hw, one_kronecker_repCode_filt]
      refine congrArg diagonal (funext fun x => if_congr ?_ rfl rfl)
      exact ⟨fun h => ⟨fun h' => absurd h' hw, fun _ => h⟩, fun h => h.2 hw⟩
  have hfilt := one_kronecker_fFilt_eq_diagonal Q (insert q S) Pd hPd
  have hrT : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w = r q + ∑ w ∈ S, r w := fun r => sum_insert hq
  have hrS : ∀ (r : W → ℕ), ∀ w ∈ S, r w ≤ ∑ v ∈ S, r v := fun r w hw =>
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  have hrep : ∀ (r : W → ℕ) (u : (W → F2) × (W → MemTower.κS → F2)),
      (∀ w ∈ insert q S, Pd w (r w) (u.1 w, u.2 w)) → ∀ w ∈ S, repWt (synE.symm (u.2 w)) ≤ r w :=
    fun r u hu w hw => (hu w (mem_insert_of_mem hw)).2 fun e => hq (e ▸ hw)
  have hbits : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w + s ≤ 1 → ∀ u' u,
      (∀ w ∈ insert q S, Pd w (r w) (u.1 w, u.2 w)) → X u' u ≠ 0 →
      ∀ w ∈ S, repWt (synE.symm (u'.2 w)) ≤ r w + s ∧ u'.1 w = u.1 w := by
    intro r hr u' u hu h0
    refine ctlGPart_controls hq P hFs hκ hr u' u (hrep r u hu) fun h => h0 ?_
    rw [← hOp] at h
    rw [hX, h, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have hgab : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w + s ≤ 1 → ∀ u' u,
      (∀ w ∈ insert q S, Pd w (r w) (u.1 w, u.2 w)) → ∃ s', r q + s' ≤ ∑ w ∈ insert q S, r w + s ∧
        MemTower.sCodeF.IsGab 1 (P₀ (labOf S u.1))
          (sliceAt q Op (repWords u') (repWords u)) s' := by
    intro r hr u' u hu
    rw [← hP₀]
    exact ctlGPart_isGab hq hP hU hFs hκ hr u' u (hrep r u hu)
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · -- the gadget propagation property
    rw [hfilt, hfilt]
    ext u' u
    rw [mul_diagonal, diagonal_mul, mul_diagonal, ← hXdef]
    by_cases hu : ∀ w ∈ insert q S, Pd w (r w) (u.1 w, u.2 w)
    swap
    · rw [ite_eq_right hu, mul_zero, mul_zero]
    by_cases h0 : X u' u = 0
    · rw [h0, mul_zero, zero_mul]
    have hout : ∀ w ∈ insert q S, Pd w (∑ v ∈ insert q S, r v + s) (u'.1 w, u'.2 w) := by
      intro w hw
      by_cases hwq : w = q
      · rw [hwq]
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        obtain ⟨s', hs', hgb⟩ := hgab r hr u' u hu
        have he := congrFun (congrFun (hgb.prop (r q) (by omega)) (u'.1 q, u'.2 q))
          (u.1 q, u.2 q)
        rw [one_kronecker_sCodeF_filt, one_kronecker_sCodeF_filt, mul_diagonal, diagonal_mul,
          mul_diagonal, ← hX, ite_eq_left ((hu q (mem_insert_self q S)).1 rfl), mul_one,
          mul_one] at he
        by_cases hE : ∃ E : Pauli (Fin 7), E.weight ≤ r q + s' ∧
            Pauli.syndrome DepthOne.sFrame.gen E = u'.2 q
        · obtain ⟨E, h1, h2⟩ := hE
          exact ⟨E, h1.trans hs', h2⟩
        · rw [ite_eq_right hE, zero_mul] at he
          exact absurd he.symm h0
      · have hwS : w ∈ S := (mem_insert.1 hw).resolve_left hwq
        refine ⟨fun h => absurd h hwq, fun _ => ?_⟩
        have := (hbits r hr u' u hu h0 w hwS).1
        have := hrS r w hwS
        have := hrT r
        change repWt (synE.symm (u'.2 w)) ≤ _
        omega
    rw [ite_eq_left hout, one_mul]
  · -- the gadget correctness property up to the labels
    refine ⟨fun g => Matrix.of fun ρ' ρ => (X * ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ
      BlockCode.fFilt Q (insert q S) r)) (Function.update g.val q (t g), ρ')
        (Function.update g.val q 0, ρ), ?_⟩
    have hG : ∀ g, (labFam (ctl1 S q P₀) S).op g = ctl1 S q P₀ * projOn S g := fun g => rfl
    rw [hfilt]
    ext u' u
    rw [Matrix.sum_apply]
    simp only [hG, kroneckerMap_apply, of_apply, mul_diagonal, projOn]
    rw [← hXdef]
    by_cases hu : ∀ w ∈ insert q S, Pd w (r w) (u.1 w, u.2 w)
    swap
    · have hu' : ∀ x : W → F2, (∀ w ∈ insert q S, Pd w (r w) (x w, u.2 w)) = False :=
        fun _ => eq_false hu
      simp only [hu', ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hu' : ∀ x : W → F2, (∀ w ∈ insert q S, Pd w (r w) (x w, u.2 w)) = True :=
      fun _ => eq_true hu
    simp only [hu', ↓reduceIte, mul_one, mul_ite, mul_zero, ite_mul, zero_mul]
    refine Eq.trans ?_ (Finset.sum_eq_single (labOf S u.1) (fun g _ hg => ?_)
      (fun h => absurd (mem_univ _) h)).symm
    swap
    · exact ite_eq_right fun e => hg e.symm
    rw [ite_eq_left rfl]
    set l := labOf S u.1 with hl
    simp only [ctl1, of_apply]
    by_cases hag : ∀ w, w ≠ q → u'.1 w = u.1 w
    · rw [ite_eq_left hag]
      obtain ⟨s', hs', hgb⟩ := hgab r hr u' u hu
      obtain ⟨A, hA⟩ := hgb.correct (r q) (by omega)
      have huq := (hu q (mem_insert_self q S)).1 rfl
      have e : ∀ (x₁ : W → F2) (v : (W → F2) × (W → MemTower.κS → F2)),
          (∀ w, w ≠ q → x₁ w = v.1 w) → ∀ y,
            Function.update (repWords (x₁, v.2)) q y = Function.update (repWords v) q y := by
        intro x₁ v h y
        funext w
        by_cases hw : w = q
        · rw [hw, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hw, Function.update_of_ne hw]
          change repEq.symm (x₁ w, v.2 w) = repEq.symm (v.1 w, v.2 w)
          rw [h w hw]
      have hent : ∀ x' x : W → F2, (∀ w, w ≠ q → x' w = u'.1 w) →
          (∀ w, w ≠ q → x w = u.1 w) →
            X (x', u'.2) (x, u.2) = P₀ l (x' q) (x q) * A (u'.2 q) (u.2 q) := by
        intro x' x h1 h2
        have hs : sliceAt q Op (repWords (x', u'.2)) (repWords (x, u.2)) =
            sliceAt q Op (repWords u') (repWords u) := by
          simp only [sliceAt, e x' u' h1, e x u h2]
        have h := congrFun (congrFun hA (x' q, u'.2 q)) (x q, u.2 q)
        rw [one_kronecker_sCodeF_filt, mul_diagonal, ite_eq_left huq, mul_one, ← hs] at h
        rw [hX]
        exact h
      have hmove : X (Function.update l.val q (t l), u'.2) (Function.update l.val q 0, u.2) =
          X (Function.update u'.1 q (t l), u'.2) (Function.update u.1 q 0, u.2) := by
        have hlv : ∀ v ∈ S, l.val v = u.1 v := fun v hv => ite_eq_left hv
        refine hXloc.apply_eq (σ := fun w => (Function.update l.val q (t l) w, u'.2 w))
          (τ := fun w => (Function.update l.val q 0 w, u.2 w))
          (σ' := fun w => (Function.update u'.1 q (t l) w, u'.2 w))
          (τ' := fun w => (Function.update u.1 q 0 w, u.2 w)) (fun v hv => ?_) (fun v hv => ?_)
          (fun v hv => ?_)
        · by_cases hvq : v = q
          · rw [hvq, Function.update_self, Function.update_self]
          · have hvS : v ∈ S := (mem_insert.1 hv).resolve_left hvq
            rw [Function.update_of_ne hvq, Function.update_of_ne hvq, hlv v hvS, hag v hvq]
        · by_cases hvq : v = q
          · rw [hvq, Function.update_self, Function.update_self]
          · have hvS : v ∈ S := (mem_insert.1 hv).resolve_left hvq
            rw [Function.update_of_ne hvq, Function.update_of_ne hvq, hlv v hvS]
        · have hvq : v ≠ q := fun e => hv (e ▸ mem_insert_self q S)
          have hvS : v ∉ S := fun h => hv (mem_insert_of_mem h)
          simp only [Function.update_of_ne hvq, l.property v hvS, hag v hvq, Prod.mk.injEq,
            true_and]
      rw [hmove, hent (Function.update u'.1 q (t l)) (Function.update u.1 q 0)
          (fun w hw => Function.update_of_ne hw _ _) (fun w hw => Function.update_of_ne hw _ _),
        Function.update_self, Function.update_self, ht, one_mul]
      exact hent u'.1 u.1 (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [ite_eq_right hag, zero_mul]
      by_contra h0
      push Not at hag
      obtain ⟨w, hwq, hne⟩ := hag
      by_cases hwS : w ∈ S
      · exact hne (hbits r hr u' u hu h0 w hwS).2
      · have hwT : w ∉ insert q S := fun h => hwS ((mem_insert.1 h).resolve_left hwq)
        exact h0 (hXloc.1 (fun v => (u'.1 v, u'.2 v)) (fun v => (u.1 v, u.2 v))
          ⟨w, hwT, fun e => hne (congrArg Prod.fst e)⟩)

end Ctl

/-! ### Data slices of the transversal controlled gadgets -/

section Slices

open CompiledEC
open scoped Pointwise

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

omit [Fintype W] in
/-- **The column operators of a controlled gate are linear in their coefficients.** -/
theorem sum_smul_ctlGMat {ι : Type} (t : Finset ι) (S : Finset W) (q : W)
    (P : Lab S → Matrix F2 F2 ℂ) (c : ι → ℂ) (κ : ι → Lab S → ℂ) :
    ∑ g ∈ t, c g • ctlGMat S q P (κ g) = ctlGMat S q P fun ℓ => ∑ g ∈ t, c g * κ g ℓ := by
  ext σ' σ
  simp only [ctlGMat, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  · simp

/-- **The operators of the column `i` of a transversal controlled gadget**: anything if the
column is faulty, a column operator of the gate if it is good. -/
def ctlGCol (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ) (Fs : Finset (Fin 7))
    (i : Fin 7) : Set (Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ) :=
  {M | ∃ K, (i ∈ Fs ∨ ∃ κ, K = ctlGMat S q P κ) ∧
    M = placeOn (X := fun _ => Fin 7 → F2) (insert q S)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) i K))}

/-- The identity is a partial transversal controlled gadget with no column. -/
theorem one_mem_ctlGPart (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ)
    (Fs : Finset (Fin 7)) : 1 ∈ ctlGPart S q P Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by
    rw [QCode.transversalOp_one, placeOn_one]⟩

/-- **A column after the first `i` columns of a transversal controlled gadget** gives the first
`i + 1` columns. -/
theorem ctlGCol_mul_ctlGPart (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ)
    (Fs : Finset (Fin 7)) (i : Fin 7) :
    ctlGCol S q P Fs i * ctlGPart S q P Fs i.val ⊆ ctlGPart S q P Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨Wc, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update Wc i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change placeOn _ _ * placeOn _ _ = _
    rw [← placeOn_mul, QCode.transversalOp_mul]
    congr 2
    funext l
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.update_self, hW1 l le_rfl, Matrix.mul_one]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, Matrix.one_mul]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The data slices of a location of the column `i` of a controlled gadget** are operators of
the column `i`: anything if the location is faulty, a column operator of the gate if it is ideal
up to operators on the environments and its Kraus operators are column operators of the gate
placed on the wires `(w, dW i)`, `w ∈ insert q S`. -/
theorem dslice_mem_ctlGCol {S : Finset W} {q : W} (P : Lab S → Matrix F2 F2 ℂ)
    (Fs : Finset (Fin 7)) (i : Fin 7) (g : WLoc (W × ECQ2))
    (hg : ∀ a, ∃ κ, g.fam.op a = liftI (colι (insert q S) i) (ctlGMat S q P κ))
    {M : Matrix (L1 W Eb) (L1 W Eb) ℂ} (hM : IsBlockLocal M (insert q S ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ A : g.fam.idx → Matrix (W × ECQ2 → Eb) (W × ECQ2 → Eb) ℂ,
      M = ∑ a, g.fam.op a ⊗ₖ A a) (u u' : W → EnvE2 Eb) :
    dslice u u' M ∈ ctlGCol S q P Fs i := by
  rw [dslice_eq_column hM]
  refine ⟨_, ?_, rfl⟩
  by_cases hi : i ∈ Fs
  · exact Or.inl hi
  · obtain ⟨A, rfl⟩ := hid hi
    choose κ hκ using hg
    rw [colK_sum]
    have h : ∀ a, colK u u' (g.fam.op a ⊗ₖ A a) (insert q S) i =
        (if ∀ c, (u c).1 = (u' c).1 then A a (envOf u) (envOf u') else 0) •
          ctlGMat S q P (κ a) := fun a => by
      rw [hκ a, colK_ideal]
      congr
    exact Or.inr ⟨_, (Finset.sum_congr rfl fun a _ => h a).trans (sum_smul_ctlGMat _ S q P _ _)⟩

/-- **The data slices of the first `m ≤ 7` locations of a transversal controlled gadget** lie in
the span of the partial transversal controlled gadgets. -/
theorem dslice_chain_mem_ctlGPart (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ)
    (Fs : Finset (Fin 7)) (f : ℕ → KFam (L1 W Eb)) (a0 : ℕ)
    (hf : ∀ (i : Fin 7) k (u u' : W → EnvE2 Eb),
      dslice u u' ((f (a0 + i.val)).op k) ∈ Submodule.span ℂ (ctlGCol S q P Fs i)) :
    ∀ m ≤ 7, ∀ p (u u' : W → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (ctlGPart S q P Fs m)
  | 0, _, _, u, u' => by
    change dslice u u' 1 ∈ _
    rw [dslice_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_ctlGPart S q P Fs))
  | m + 1, hm, p, u, u' => by
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ _
    rw [dslice_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have h := Submodule.mul_mem_mul (hf ⟨m, by omega⟩ p.2 u u'')
      (dslice_chain_mem_ctlGPart S q P Fs f a0 hf m (by omega) p.1 u'' u')
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (ctlGCol_mul_ctlGPart S q P Fs ⟨m, by omega⟩) h

end Slices

/-! ### The columns of the controlled phase gate -/

section Phase

/-- **The power of the phase gate read from the controls `S`**: `j` if every control has the
value `1`, `0` otherwise. -/
def phExp (S : Finset W) (j : ZMod 4) (s : Lab S) : ZMod 4 :=
  if ∀ w ∈ S, s.val w = 1 then j else 0

omit [Fintype W] [DecidableEq W] in
/-- The power of the phase gate of the wires is the power of the phase gate of the memory. -/
theorem phaseM_eq_memEC (j : ZMod 4) : phaseM j = MemEC.phaseM j := by
  ext x y
  rcases f2_cases x with rfl | rfl <;> simp [phaseM, MemEC.phaseM, diagonal_apply]

open CompiledEC in
/-- **The Kraus operators of the column `i` of a controlled power of the phase gate** are column
operators of the gate placed on the wires `(w, dW i)`, `w ∈ insert q c`: the column of the
power `S^{-j}` is the inverse of the power read from the copy `i` of the control. -/
theorem exists_cphase_col_op (c : Option W) (q : W) (j : ZMod 4) (i : Fin 7)
    (a : Lab (c.map (col i)).toFinset) :
    ∃ κ, ((WLoc.cphase c q (-j)).map (col i)).fam.op a =
      liftI (colι (insert q c.toFinset) i)
        (ctlGMat c.toFinset q (fun l => phaseM (-phExp c.toFinset j l)) κ) := by
  have hD : (c.map (col i)).toFinset = c.toFinset.map (col i) := toFinset_optionMap (col i) c
  refine ⟨fun ℓ => if ∀ w ∈ c.toFinset, ℓ.val w = a.val (col i w) then 1 else 0, ?_⟩
  dsimp only [WLoc.map, WLoc.fam, labFam]
  generalize (c.map (col i)).toFinset = D' at a hD ⊢
  set S := c.toFinset with hS
  ext σ' σ
  rw [projOn, mul_diagonal]
  simp only [ctl1, liftI, ctlGMat, of_apply, Function.comp_apply]
  set ι := colι (insert q S) i
  set qT : {x // x ∈ insert q S} := ⟨q, mem_insert_self q S⟩
  have hcl : ∀ w ∈ S, (colLab S q (σ ∘ ι)).val w = σ (col i w) := by
    intro w hw
    simp only [colLab, labOf, hw, mem_insert_of_mem hw, ↓reduceIte, ↓reduceDIte,
      Function.comp_apply]
    rfl
  have hD'all : ∀ p : W × ECQ2 → Prop, (∀ x ∈ D', p x) ↔ ∀ w ∈ S, p (col i w) := by
    intro p
    rw [hD, Finset.forall_mem_map]
  have hlD : ∀ x ∈ D', (labOf D' σ).val x = σ x := fun x hx => ite_eq_left hx
  have hκ : (∀ w ∈ S, (colLab S q (σ ∘ ι)).val w = a.val (col i w)) ↔ labOf D' σ = a := by
    rw [labOf_eq_iff, hD'all fun x => σ x = a.val x]
    exact forall₂_congr fun w hw => by rw [hcl w hw]
  have hE : (if ∀ w ∈ D', (labOf D' σ).val w = 1 then -j else 0) =
      -phExp S j (colLab S q (σ ∘ ι)) := by
    have hp : (∀ w ∈ D', (labOf D' σ).val w = 1) ↔ ∀ w ∈ S, (colLab S q (σ ∘ ι)).val w = 1 := by
      rw [hD'all fun x => (labOf D' σ).val x = 1]
      refine forall₂_congr fun w hw => ?_
      rw [hcl w hw, hlD _ ((hD'all (· ∈ D')).1 (fun _ h => h) w hw)]
    rw [phExp]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hp.1 h1) h2
    · exact absurd (hp.2 h2) h1
    · rw [neg_zero]
  have hc : (OffImg ι σ' σ ∧ ∀ x, x ≠ qT → σ' (ι x) = σ (ι x)) ↔
      ∀ x, x ≠ col i q → σ' x = σ x := by
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hx' : ∃ y, ι y = x
      · obtain ⟨y, rfl⟩ := hx'
        exact h2 y fun e => hx (by rw [e]; rfl)
      · exact h1 x fun y hy => hx' ⟨y, hy⟩
    · intro h
      refine ⟨fun x hx => h x fun e => hx qT (by rw [e]; rfl), fun y hy => h _ fun e => hy ?_⟩
      exact Subtype.ext (congrArg Prod.fst e)
  rw [hE]
  by_cases h : ∀ x, x ≠ col i q → σ' x = σ x
  · obtain ⟨h1, h2⟩ := hc.2 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
    by_cases hg : labOf D' σ = a
    · rw [ite_eq_left hg, ite_eq_left (hκ.2 hg), mul_one, one_mul]
      rfl
    · rw [ite_eq_right hg, ite_eq_right fun h' => hg (hκ.1 h'), mul_zero, zero_mul]
  · rw [ite_eq_right h, zero_mul]
    by_cases h1 : OffImg ι σ' σ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hc.1 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

omit [Fintype W] [DecidableEq W] in
/-- The locations of the gadget of a power of the phase gate after its seven columns act on no
wire. -/
theorem mfGad_gad_cphase_pad (c : Option W) (q : W) (j : ZMod 4) {l : ℕ}
    (hl : 7 ≤ l) : (mfGad W).gad (WLoc.cphase c q j) l = WLoc.idle ∅ := by
  change (gadL (WLoc.cphase c q j)).getD l (WLoc.idle ∅) = _
  rw [gadL_cphase]
  exact List.getD_eq_default _ _ (by simpa using hl)

open CompiledEC in
/-- **The power of the phase gate controlled by at most one bit is correct with at most one
fault** (Gottesman, Sections 13.1 and 15.3.1): the copy `i` of the control, if any, controls the
power `S^{-j}` on the qubit `i` of the block of the target, and these powers implement the
logical `S^j`. -/
theorem gadOK_cphase_ctl {bit : W → Bool} (c : Option W) (q : W) (j : ZMod 4)
    (h : (WLoc.cphase c q j).Ok bit) : GadOK bit (WLoc.cphase c q j) := by
  obtain ⟨hS, hqb⟩ := h
  have hq : q ∉ c.toFinset := fun hqS => by simpa [hqb] using hS q hqS
  have hcol : ∀ i : Fin 7, (mfGad W).gad (WLoc.cphase c q j) i.val =
      (WLoc.cphase c q (-j)).map (col i) := fun i => mfGad_gad_cphase c q j i
  have hpad : ∀ l, 7 ≤ l → (mfGad W).gad (WLoc.cphase c q j) l = WLoc.idle ∅ :=
    fun l hl => mfGad_gad_cphase_pad c q j hl
  set P : Lab c.toFinset → Matrix F2 F2 ℂ := fun l => phaseM (-phExp c.toFinset j l) with hP
  intro Eb _ _ e f a0 F hloc hid
  have hM : 7 ≤ (mfGad W).M := by
    change 7 ≤ vList.length + 112
    omega
  generalize (mfGad W).M = N at hM hloc hid ⊢
  intro p
  refine isGaCoh_congr_codes (Q' := mfCode.codeE (fun w => decide (w ≠ q)) e) ?_
    fun w hw => ?_
  swap
  · have hb : bit w = decide (w ≠ q) := by
      rcases mem_insert.1 hw with rfl | hwS
      · simpa using hqb
      · have hwq : w ≠ q := fun e => hq (e ▸ hwS)
        simpa [hwq] using hS w hwS
    unfold WCode.codeE
    rw [hb]
  set Fs : Finset (Fin 7) := univ.filter fun i : Fin 7 => i.val ∈ F
  have hFs : Fs.card ≤ F.card := card_le_card_of_injOn (fun i => i.val)
    (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ h => Fin.ext h)
  have hsub : ∀ l ≤ N, ∀ x,
      IsBlockLocal ((f (a0 + l)).op x) (insert q c.toFinset ×ˢ univ) := by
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
      Submodule.span ℂ (ctlGPart c.toFinset q P Fs 7) := by
    refine dslice_chain_mem_of_idle _ f a0 7 (N + 1) (fun l hl hlM x => ?_)
      (dslice_chain_mem_ctlGPart c.toFinset q P Fs f a0 (fun i x u u' => ?_) 7 le_rfl) _
      (by omega) le_rfl p
    · have h := hloc l (by omega) x
      rwa [hpad l hl] at h
    · refine Submodule.subset_span (dslice_mem_ctlGCol P Fs i ((WLoc.cphase c q (-j)).map (col i))
        (exists_cphase_col_op c q j i) ?_ (fun hi => ?_) u u')
      · have h := hloc i.val (by omega) x
        rw [hcol i, WLoc.supp_map] at h
        refine Matrix.IsSupportedOn.mono h fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
        exact mem_product.2 ⟨hw, mem_singleton_self _⟩
      · have hiF : i.val ∉ F := fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
        have h := hid i.val (by omega) hiF
        rw [hcol i] at h
        exact h x
  have hC := DepthOne.isBlockLocal_chain f a0 (N + 1)
    (fun l hl x => hsub l (by omega) x) _ le_rfl p
  generalize (KFam.chain f a0 (N + 1)).op p = C at hmem hC ⊢
  refine isGaCoh_of_reindex
    (Q₀ := fun w => (dCode (fun w => decide (w ≠ q)) w).envExt (EnvE2 Eb)
      (wk0, fun x => e (q, x))) (blkEquiv2 Eb)
    (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)) (codeE_D _ e _) (codeE_filt _ e _) ?_
  refine isGaCoh_envExt_of_slices _ (isSupportedOn_submatrix_piCongr
    (isSupportedOn_gOp hC fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)) fun u u' => ?_
  change BlockCode.IsGaCoh _ 1 (insert q c.toFinset) _ (dslice u u' C) F.card
  refine isGaCoh_of_mem_span (fun M hM => isGaCoh_ctlGPart hq (P := P)
    (fun _ => conjTranspose_phaseM_mul_self _)
    (PL := fun l => MemTower.phaseL (phExp c.toFinset j l)) (fun l => ?_)
    (P₀ := fun l => phaseM (phExp c.toFinset j l)) (fun l => ?_) (fun _ => 0)
    (fun l => by simp [phaseM]) hFs hM) (hmem u u')
  · simp only [hP, phaseM_eq_memEC]
    exact MemTower.hU_phaseM _
  · rw [MemTower.phaseL_submatrix_eF, phaseM_eq_memEC]

end Phase

/-- **The transversal phase gate is correct with at most one fault** (Gottesman, Section 13.1):
the power `S^{-j}` on the seven qubits of the block is the logical power `S^j`. -/
theorem gadOK_phase {bit : W → Bool} (q : W) (j : ZMod 4)
    (h : (WLoc.cphase none q j).Ok bit) : GadOK bit (WLoc.cphase none q j) :=
  gadOK_cphase_ctl none q j h

/-- **The phase gate controlled bitwise by a block of bits is correct with at most one fault**
(Gottesman, Section 15.3.1, pp. 288–289): the copy `i` of the bit controls the power `S^{-j}`
on the qubit `i`; a wrong copy leaves an error on one qubit. -/
theorem gadOK_cphaseBit {bit : W → Bool} (c q : W) (j : ZMod 4)
    (h : (WLoc.cphase (some c) q j).Ok bit) : GadOK bit (WLoc.cphase (some c) q j) :=
  gadOK_cphase_ctl (some c) q j h

/-- **The gadget of a power of the phase gate, controlled by at most one bit, is correct with
at most one fault.** -/
theorem gadOK_cphase {bit : W → Bool} (c : Option W) (q : W) (j : ZMod 4)
    (h : (WLoc.cphase c q j).Ok bit) : GadOK bit (WLoc.cphase c q j) := by
  cases c with
  | none => exact gadOK_phase q j h
  | some c => exact gadOK_cphaseBit c q j h

end MFGad

end HilbertMB
