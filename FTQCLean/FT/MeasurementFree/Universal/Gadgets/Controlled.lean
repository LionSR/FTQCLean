/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Columns

/-!
# Transversal gates controlled bitwise by blocks of bits (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–290): a gate of the 7-qubit code conditioned on classical
results is performed transversally, the copy `i` of every bit controlling the gate on the qubit
`i` of the target. With at most one fault or one input error, all copies of the controls but one
carry the logical values; so a Kraus operator of the gadget acts on the target as the transversal
gate read by the logical values, times an error on at most one qubit, which the 7-qubit code
corrects. This file proves it for every family `P s` of single-qubit gates, indexed by the values
`s` of the controls, that implements logical gates `PL s` transversally. The controlled Pauli
gates and the controlled powers of the phase gate are instances.

## Main definitions

* `MFGad.ctlGMat`: the operators of one column of the controlled gate, with a coefficient for every
  value of the controls.
* `MFGad.sliceAt`, `MFGad.colAt`: operators read as operators on the target, between given values
  of the controls.

## Main statements

* `MFGad.ctlG_controls`, `MFGad.ctlG_isGab`: the controls and the target of a transversal
  controlled gadget with at most one fault or one input error.
* `MFGad.isGaCoh_ctlG`: the transversal controlled gadgets are correct up to the labels.
* `MFGad.ctl_col_op`: the Kraus operators of one column of a controlled gate.
* `MFGad.gadOK_of_ctl`: the gadget of a location performed as a transversal controlled gate is
  correct with at most one fault.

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

/-! ### The column operators of a controlled gate -/

/-- The values of the controls `S` read from a column of the wires `insert q S`. -/
def colLab (S : Finset W) (q : W) (σ : {c // c ∈ insert q S} → F2) : Lab S :=
  labOf S fun w => if h : w ∈ insert q S then σ ⟨w, h⟩ else 0

/-- **The column operators of a controlled single-qubit gate**: on a column of the wires
`insert q S`, the gate `P s` on the target `q` for the values `s` of the controls `S`, with a
coefficient `κ s`. -/
noncomputable def ctlGMat (S : Finset W) (q : W) (P : Lab S → Matrix F2 F2 ℂ) (κ : Lab S → ℂ) :
    Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ :=
  Matrix.of fun σ' σ => if ∀ c, c ≠ ⟨q, mem_insert_self q S⟩ → σ' c = σ c then
    κ (colLab S q σ) * P (colLab S q σ) (σ' ⟨q, mem_insert_self q S⟩)
      (σ ⟨q, mem_insert_self q S⟩) else 0

omit [Fintype W] in
/-- **Combinations of column operators of a controlled gate are column operators of the gate.** -/
theorem exists_eq_ctlGMat_of_mem_span {ι : Type} {S : Finset W} {q : W}
    {P : Lab S → Matrix F2 F2 ℂ} {κ : ι → Lab S → ℂ}
    {K : Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ}
    (hK : K ∈ Submodule.span ℂ (Set.range fun a => ctlGMat S q P (κ a))) :
    ∃ κ', K = ctlGMat S q P κ' := by
  induction hK using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨κ a, rfl⟩
  | zero => exact ⟨0, by ext; simp [ctlGMat]⟩
  | add x y _ _ hx hy =>
    obtain ⟨κ₁, rfl⟩ := hx
    obtain ⟨κ₂, rfl⟩ := hy
    refine ⟨κ₁ + κ₂, ?_⟩
    ext σ' σ
    simp only [ctlGMat, Matrix.add_apply, of_apply, Pi.add_apply]
    split_ifs <;> ring
  | smul c x _ hx =>
    obtain ⟨κ₁, rfl⟩ := hx
    refine ⟨c • κ₁, ?_⟩
    ext σ' σ
    simp only [ctlGMat, Matrix.smul_apply, of_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- **The column of an operator on the wires `insert q S` as an operator on the target**,
between the values `z'` and `z` of the controls. -/
def colAt (S : Finset W) (q : W)
    (V : Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ) (z' z : W → F2) :
    Matrix F2 F2 ℂ :=
  Matrix.of fun t' t => V (fun c => if c.val = q then t' else z' c.val)
    (fun c => if c.val = q then t else z c.val)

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

/-! ### Transversal controlled gadgets in decoded coordinates -/

/-- **The operator on the block `q` between words `z'` and `z` of the other blocks.** -/
def sliceAt (q : W) (Op : Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ) (z' z : W → Fin 7 → F2) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun y' y => Op (Function.update z' q y') (Function.update z q y)

/-- **A transversal operator on the wires `insert q S` between words of the other blocks** is
the product of its columns as operators on the target, if the words agree off `insert q S`. -/
theorem sliceAt_placeOn (S : Finset W) (q : W)
    (Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ)
    (z' z : W → Fin 7 → F2) :
    sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) z' z =
      (if ∀ v ∉ insert q S, z' v = z v then (1 : ℂ) else 0) •
        piKron (fun i => colAt S q (Wc i) (fun w => z' w i) (fun w => z w i)) := by
  ext y' y
  have h1 : (∀ v ∉ insert q S, Function.update z' q y' v = Function.update z q y v) ↔
      ∀ v ∉ insert q S, z' v = z v := by
    refine forall₂_congr fun v hv => ?_
    have hvq : v ≠ q := fun e => hv (e ▸ mem_insert_self q S)
    rw [Function.update_of_ne hvq, Function.update_of_ne hvq]
  have h2 : ∀ (z : W → Fin 7 → F2) (x : Fin 7 → F2) (i : Fin 7),
      (fun c : {c // c ∈ insert q S} => Function.update z q x c.val i) =
        fun c => if c.val = q then x i else z c.val i := by
    intro z x i
    funext c
    rw [Function.update_apply]
    split_ifs <;> rfl
  rw [Matrix.smul_apply, piKron_apply, smul_eq_mul, sliceAt, of_apply, placeOn_apply,
    QCode.transversalOp_apply]
  simp only [h2]
  by_cases h : ∀ v ∉ insert q S, z' v = z v
  · rw [ite_eq_left (h1.2 h), ite_eq_left h, one_mul]
    rfl
  · rw [ite_eq_right (fun h' => h (h1.1 h')), ite_eq_right h, zero_mul]

/-- The words of the data wires of the blocks decoded to `u` by the repetition code. -/
noncomputable def repWords (u : (W → F2) × (W → MemTower.κS → F2)) : W → Fin 7 → F2 :=
  fun w => repEq.symm (u.1 w, u.2 w)

/-- **The controls of a nonzero entry of a transversal controlled gadget**: between words of the
repetition code whose input copies of the controls have at most `r w` errors, the output copies
of the controls have at most `r w + s` errors and keep the logical values. -/
theorem ctlG_controls {S : Finset W} {q : W} (hq : q ∉ S) (P : Lab S → Matrix F2 F2 ℂ)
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
theorem ctlG_isGab {S : Finset W} {q : W} (hq : q ∉ S) {P : Lab S → Matrix F2 F2 ℂ}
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
theorem isGaCoh_ctlG {S : Finset W} {q : W} (hq : q ∉ S) {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ l, (P l)ᴴ * P l = 1) {PL : Lab S → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hU : ∀ l, piKron (fun _ : Fin 7 => P l) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * PL l)
    {P₀ : Lab S → Matrix F2 F2 ℂ} (hP₀ : ∀ l, (PL l).submatrix MemTower.eF MemTower.eF = P₀ l)
    (t : Lab S → F2) (ht : ∀ l, P₀ l (t l) 0 = 1)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ}
    (hWc : ∀ i, i ∉ Fs → ∃ κ, Wc i = ctlGMat S q P κ) :
    BlockCode.IsGaCoh (dCode fun w => decide (w ≠ q)) 1 (insert q S) (labFam (ctl1 S q P₀) S)
      (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) s := by
  classical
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
    · obtain ⟨κ, h⟩ := hWc i hi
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
    refine ctlG_controls hq P hFs hκ hr u' u (hrep r u hu) fun h => h0 ?_
    rw [← hOp] at h
    rw [hX, h, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have hgab : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w + s ≤ 1 → ∀ u' u,
      (∀ w ∈ insert q S, Pd w (r w) (u.1 w, u.2 w)) → ∃ s', r q + s' ≤ ∑ w ∈ insert q S, r w + s ∧
        MemTower.sCodeF.IsGab 1 (P₀ (labOf S u.1))
          (sliceAt q Op (repWords u') (repWords u)) s' := by
    intro r hr u' u hu
    rw [← hP₀]
    exact ctlG_isGab hq hP hU hFs hκ hr u' u (hrep r u hu)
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

/-! ### The gadget of a transversal controlled gate -/

section Gadget

open CompiledEC

/-- **The Kraus operators of the column `i` of a controlled gate** are its column operators
placed on the wires `(w, dW i)`, `w ∈ insert q S`, with the coefficient of one value of the
controls: the controls `T` are the copies `i` of the bits `S`, and the gate `U` read from them is
the gate `P` read from the values of `S`. -/
theorem ctl_col_op {S : Finset W} {q : W} {i : Fin 7} {T : Finset (W × ECQ2)}
    (hT : T = S.map (col i)) {U : Lab T → Matrix F2 F2 ℂ} {P : Lab S → Matrix F2 F2 ℂ}
    (hU : ∀ σ, U (labOf T σ) = P (labOf S (σ ∘ col i))) (a : Lab T) :
    (labFam (ctl1 T (col i q) U) T).op a = liftI (colι (insert q S) i)
      (ctlGMat S q P fun ℓ => if ∀ w ∈ S, ℓ.val w = a.val (col i w) then 1 else 0) := by
  ext σ' σ
  change (ctl1 T (col i q) U * projOn T a) σ' σ = _
  rw [projOn, mul_diagonal]
  simp only [ctl1, liftI, ctlGMat, of_apply, Function.comp_apply]
  set ι := colι (insert q S) i
  set qT : {x // x ∈ insert q S} := ⟨q, mem_insert_self q S⟩
  have hcl : colLab S q (σ ∘ ι) = labOf S (σ ∘ col i) := labOf_eq_labOf_iff.2 fun w hw => by
    simp only [mem_insert_of_mem hw, ↓reduceDIte]
    rfl
  have hκ : (∀ w ∈ S, (labOf S (σ ∘ col i)).val w = a.val (col i w)) ↔ labOf T σ = a := by
    subst hT
    rw [labOf_eq_iff, Finset.forall_mem_map]
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    rw [show (labOf S (σ ∘ col i)).val w = _ from ite_eq_left hw]
    rfl
  have hc : (F2.EqOffRange ι σ' σ ∧ ∀ x, x ≠ qT → σ' (ι x) = σ (ι x)) ↔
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
  by_cases h : ∀ x, x ≠ col i q → σ' x = σ x
  · obtain ⟨h1, h2⟩ := hc.2 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, hcl, hU]
    by_cases hg : labOf T σ = a
    · rw [ite_eq_left hg, ite_eq_left (hκ.2 hg), mul_one, one_mul]
      rfl
    · rw [ite_eq_right hg, ite_eq_right fun h' => hg (hκ.1 h'), mul_zero, zero_mul]
  · rw [ite_eq_right h, zero_mul]
    by_cases h1 : F2.EqOffRange ι σ' σ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hc.1 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-- **A gate of the 7-qubit code controlled bitwise by blocks of bits is correct with at most one
fault** (Gottesman, Section 15.3.1): the location `k` applies to the qubit `q` the gate `P₀ s`
read from the bits `S`, its gadget applies to the qubit `i` of the block of `q` the gate `P s`
read from the copies `i` of the bits, and the seven gates `P s` implement the logical gate `PL s`,
which is `P₀ s` with the logical register read as one wire. The entry `t s` to `0` of every
logical gate is `1`. -/
theorem gadOK_of_ctl {bit : W → Bool} {k : WLoc W} {S : Finset W} {q : W}
    (hS : ∀ w ∈ S, bit w = true) (hqb : bit q = false) {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ l, (P l)ᴴ * P l = 1) {PL : Lab S → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hU : ∀ l, piKron (fun _ : Fin 7 => P l) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * PL l)
    {P₀ : Lab S → Matrix F2 F2 ℂ} (hP₀ : ∀ l, (PL l).submatrix MemTower.eF MemTower.eF = P₀ l)
    (t : Lab S → F2) (ht : ∀ l, P₀ l (t l) 0 = 1) (hk : k.supp = insert q S)
    (hfam : k.fam = labFam (ctl1 S q P₀) S) {g : Fin 7 → WLoc (W × ECQ2)}
    (hcol : ∀ i : Fin 7, (mfGad W).gad k i.val = g i)
    (hg : ∀ i, (g i).supp = (insert q S).map (col i))
    (hpad : ∀ l, 7 ≤ l → (mfGad W).gad k l = WLoc.idle ∅)
    (κ : ∀ i, (g i).fam.idx → Lab S → ℂ)
    (hG : ∀ i a, (g i).fam.op a = liftI (colι (insert q S) i) (ctlGMat S q P (κ i a))) :
    GadOK bit k := by
  have hq : q ∉ S := fun hqS => by simpa [hqb] using hS q hqS
  intro Eb _ _
  refine gadOK_of_columns (bit' := fun w => decide (w ≠ q)) hk (fun w hw => ?_) hcol hg hpad _ hG
    (fun Fs s hFs Wc hWc => ?_) fun h => h.elim q
  · rcases mem_insert.1 hw with rfl | hwS
    · simpa using hqb
    · have hwq : w ≠ q := fun e => hq (e ▸ hwS)
      simpa [hwq] using hS w hwS
  · rw [hfam]
    exact isGaCoh_ctlG hq hP hU hP₀ t ht hFs fun i hi => exists_eq_ctlGMat_of_mem_span (hWc i hi)

end Gadget

end MFGad

end HilbertMB
