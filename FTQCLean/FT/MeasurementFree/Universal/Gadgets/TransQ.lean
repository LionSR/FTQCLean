/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Columns
/-!
# The transversal gates on qubits are correct (Section 15.3.1)

The gadgets of `idle`, `cnot` and `had` act column by column on the data wires. A fault in the
column `i` leaves an error on the qubit `i` of the blocks of the location; the 7-qubit code
corrects one error, and `CNOT` and `H` are transversal for it (Gottesman, Section 13.1).

## The argument

Up to operators on the workspaces and the environments, and with padding locations that only
multiply by scalars, the gadget is a transversal operator on the data wires whose good columns are
multiples of the column gate (`MFGad.gadOK_of_columns`). The transversal gadgets satisfy the
multi-block GPP and GCP of the 7-qubit code by Proposition 11.1
(`MemTower.isGaMB_of_mem_span_partG`), which gives the gadget properties for the logical gate
(`MFGad.gadOK_of_cols`).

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

namespace MFGad

open CompiledEC
open MemTower (partG isGaMB_of_mem_span_partG isGaMB_sCodeF eFQ)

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
  refine gadOK_of_columns (bit' := fun _ => false) rfl hbit hcol (fun i => WLoc.supp_map _ _) hpad
    (fun i _ => V i) hgate (fun Fs s hFs Wc hWc => ?_) hone
  have hc : ∀ i, ∃ c : ℂ, i ∉ Fs → Wc i = c • V i := fun i => by
    by_cases hi : i ∈ Fs
    · exact ⟨0, fun h => absurd hi h⟩
    · have h := Submodule.span_mono (Set.range_subset_iff.2 fun _ => Set.mem_singleton _) (hWc i hi)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
      exact ⟨c, fun _ => hc.symm⟩
  choose c hc using hc
  have hW : QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc =
      (∏ i, if i ∈ Fs then 1 else c i) • QCode.transversalOp (X := fun _ : Fin 7 => F2)
        fun i => if i ∈ Fs then Wc i else V i := by
    refine (congrArg _ (funext fun i => ?_)).trans
      ((QCode.transversalOpML {c // c ∈ k.supp} fun _ : Fin 7 => F2).map_smul_univ
        (fun i => if i ∈ Fs then 1 else c i) _)
    split_ifs with hi
    · rw [one_smul]
    · exact hc i hi
  have hM : placeOn (X := fun _ => Fin 7 → F2) k.supp
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc) ∈
        Submodule.span ℂ (partG k.supp V Fs 7) := by
    rw [hW, placeOn_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, fun i hi => absurd i.isLt (by omega), fun i _ hi => ite_eq_right hi, rfl⟩)
  exact ((isGaMB_sCodeF (isGaMB_of_mem_span_partG k.supp V hV hU Fs hM)).mono hFs).isGaCoh.of_spanLE
    fun _ => hlog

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
  obtain ⟨hcol, hpad⟩ := gad_eq_cols (k := WLoc.idle S) rfl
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
  obtain ⟨hcol, hpad⟩ := gad_eq_cols (k := WLoc.cnot a b) rfl
  set a' : {c // c ∈ (WLoc.cnot a b).supp} := ⟨a, Stab.mem_pairBlocks_left a b⟩
  set b' : {c // c ∈ (WLoc.cnot a b).supp} := ⟨b, Stab.mem_pairBlocks_right a b⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  intro Eb _ _ e f a0 F hloc hid p
  refine (gadOK_of_cols (k := WLoc.cnot a b) (fun w hw => ?_) hcol hpad
    (fun _ => Stab.blkCX a' b' F2) (fun _ => Stab.blkCX_unitary ZModModule.add_self hab')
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
  obtain ⟨hcol, hpad⟩ := gad_eq_cols (k := WLoc.had a) rfl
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
