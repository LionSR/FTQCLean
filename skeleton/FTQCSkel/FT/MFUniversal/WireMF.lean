/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.Level
import FTQCSkel.FT.MFUniversal.WireSpec

/-!
# The measurement-free `FT(C)` as a circuit with classical wires (Section 15.3.1)

The measurement-free compiled circuit `GSpec.compileMF` of `FTQCSkel.FT.MFUniversal.Level` is a
circuit with classical wires (`WSpec`): its wires are the qubits `(b, q)` of the blocks, the
record bits of the EC gadgets and of the verifications being the bits; its locations are
transversal `CNOT`s and idles, preparations of ancilla blocks, `CNOT`s, Hadamard gates, resets
of record bits, copies of a qubit onto a record bit (each onto a bit reset just before) and
Pauli corrections of one qubit controlled by fourteen record bits. Every Kraus operator of a
location of `compileMF` is a combination of the Kraus operators of the corresponding location
of the circuit with classical wires, which has the finer labels, so the two circuits have the
same ideal outcome distribution.

## Main definitions

* `MFSteane.mfBit`: the record bits among the qubits of a block.
* `GSpec.wMF`: the measurement-free compiled circuit as a circuit with classical wires.

## Main statements

* `MFSteane.exists_wloc_mfGate`: the measurement-free EC gadget, location by location.
* `GSpec.exists_wloc_col`: the columns of the transversal gadgets.
* `GSpec.exists_wspec_compileMF`, `GSpec.spanLE_wMF`, `GSpec.ideal_wMF`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Wire

namespace Wire

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The projectors on the values of the wires of `D` sum to the identity. -/
theorem sum_projOn (D : Finset W) : ∑ s, projOn D s = 1 := by
  ext σ τ
  simp only [projOn, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · simp [h]
  · simp [h]

/-- **A gate is a combination of the Kraus operators of the gate reading wires.** -/
theorem mem_span_labFam (U : Matrix (W → F2) (W → F2) ℂ) (D : Finset W) :
    U ∈ Submodule.span ℂ (Set.range (labFam U D).op) := by
  have h : ∑ s, U * projOn D s ∈ Submodule.span ℂ (Set.range (labFam U D).op) :=
    Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨s, rfl⟩
  rwa [← Matrix.mul_sum, sum_projOn, Matrix.mul_one] at h

/-- The single-qubit operator `e` on the wire `w` as a product operator. -/
theorem piKron_update_one (w : W) (e : Matrix F2 F2 ℂ) :
    piKron (Function.update (fun _ : W => (1 : Matrix F2 F2 ℂ)) w e) = on1 w e := by
  ext σ τ
  rw [piKron_update_apply, on1, Matrix.of_apply]
  by_cases h : ∀ v, v ≠ w → σ v = τ v
  · rw [ite_eq_left h, Finset.prod_eq_one fun v hv => ?_, mul_one]
    rw [Matrix.one_apply, ite_eq_left (h v (by simpa using hv))]
  · rw [ite_eq_right h]
    simp only [not_forall] at h
    obtain ⟨v, hv, hne⟩ := h
    rw [Finset.prod_eq_zero (i := v) (by simpa using hv)
      (by rw [Matrix.one_apply, ite_eq_right hne]), mul_zero]

end Wire

namespace MFSteane

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 EnvSlice SteaneCh

/-- **The record bits among the qubits of a block**: the records of the EC gadget and of the two
verifications of its ancillas. -/
def mfBit : ECQ2 → Bool
  | Sum.inl (Sum.inl _) => false
  | Sum.inl (Sum.inr _) => true
  | Sum.inr (_, Sum.inl _) => false
  | Sum.inr (_, Sum.inr _) => true

-- SKEL unit=g15.mw_mf size=L route=mfGate_prim case by case, WLoc.map along ι; copies in measSub
/-- **The measurement-free Steane EC gadget as locations of a circuit with classical wires**:
every location is a well-typed location on its qubits whose labelled Kraus operators span the
Kraus operators of the location, and every copy writes onto a record bit reset earlier in the
gadget and not touched in between. -/
theorem exists_wloc_mfGate : ∃ κ : ℕ → WLoc ECQ2,
    (∀ p < mfN, (κ p).Ok mfBit ∧ (κ p).supp ⊆ mfSupp p ∧ KFam.SpanLE (mfGate p) (κ p).fam) ∧
      ∀ p < mfN, ∀ q c, κ p = WLoc.copy q c →
        ∃ i < p, κ i = WLoc.reset c ∧ ∀ l, i < l → l < p → c ∉ (κ l).supp := by
  sorry

end MFSteane

namespace CompiledEC

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh MFSteane

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

/-- **The transversal `CNOT` on the column `i` of two blocks** is the `CNOT` between their data
qubits `i`. -/
theorem liftI_colι_blkCX (b₁ b₂ : B) (i : Fin 7) :
    liftI (colι (pairBlocks b₁ b₂) i)
        (blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2) =
      DepthOne.permM (Wire.cnotMap (b₁, dq i) (b₂, dq i)) := by
  set j₁ : {c // c ∈ pairBlocks b₁ b₂} := ⟨b₁, mem_pairBlocks_left b₁ b₂⟩
  set j₂ : {c // c ∈ pairBlocks b₁ b₂} := ⟨b₂, mem_pairBlocks_right b₁ b₂⟩
  have hj : ∀ c : {c // c ∈ pairBlocks b₁ b₂}, colι _ i c = (b₂, dq i) ↔ c = j₂ := fun c => by
    simp [colι, j₂, Subtype.ext_iff]
  have key : ∀ σ τ : B × ECQ2 → F2, σ = Wire.cnotMap (b₁, dq i) (b₂, dq i) τ ↔
      OffImg (colι (pairBlocks b₁ b₂) i) σ τ ∧
        σ ∘ colι _ i = blkCXBits j₁ j₂ (τ ∘ colι _ i) := by
    intro σ τ
    constructor
    · rintro rfl
      refine ⟨fun x hx => ?_, funext fun c => ?_⟩
      · rw [Wire.cnotMap,
          Function.update_of_ne (show x ≠ (b₂, dq i) from fun e => hx j₂ e.symm)]
      · by_cases hc : c = j₂
        · rw [hc]
          simp [Wire.cnotMap, blkCXBits, colι, j₁, j₂]
        · rw [Function.comp_apply, Wire.cnotMap, Function.update_of_ne (fun e => hc ((hj c).1 e)),
            blkCXBits, Function.update_of_ne hc]
          rfl
    · rintro ⟨h1, h2⟩
      funext x
      by_cases hx : ∃ c, colι (pairBlocks b₁ b₂) i c = x
      · obtain ⟨c, rfl⟩ := hx
        have e := congrFun h2 c
        by_cases hc : c = j₂
        · rw [hc] at e ⊢
          simp only [Function.comp_apply, blkCXBits, Function.update_self] at e
          change σ (b₂, dq i) = Function.update τ (b₂, dq i) _ (b₂, dq i)
          rw [Function.update_self]
          exact e
        · rw [Function.comp_apply, blkCXBits, Function.update_of_ne hc] at e
          rw [Wire.cnotMap, Function.update_of_ne (fun e' => hc ((hj c).1 e')), e]
          rfl
      · simp only [not_exists] at hx
        rw [h1 x hx, Wire.cnotMap,
          Function.update_of_ne (show x ≠ (b₂, dq i) from fun e => hx j₂ e.symm)]
  ext σ τ
  simp only [liftI, blkCX, DepthOne.permM_apply, Matrix.of_apply]
  by_cases h' : σ = Wire.cnotMap (b₁, dq i) (b₂, dq i) τ
  · obtain ⟨h1, h2⟩ := (key σ τ).1 h'
    rw [ite_eq_left h', ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h']
    by_cases h1 : OffImg (colι (pairBlocks b₁ b₂) i) σ τ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h' ((key σ τ).2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

/-- **A column of a transversal gadget as a location of a circuit with classical wires**: an
idle or a `CNOT` on the data qubits `i` of the blocks of the gate. -/
theorem exists_wloc_col (g : DGate B) (i : Fin 7) : ∃ k : WLoc (B × ECQ2),
    k.Ok (fun x => mfBit x.2) ∧ k.supp ⊆ g.blk ×ˢ {dq i} ∧
      KFam.SpanLE (liftK (colι g.blk i) (KFam.unitFam g.colGate)) k.fam := by
  cases g with
  | idle S =>
    refine ⟨WLoc.idle (S ×ˢ {dq i}), fun w hw => ?_, subset_rfl, fun _ => ?_⟩
    · rw [Finset.mem_product, Finset.mem_singleton] at hw
      change mfBit w.2 = false
      rw [hw.2]
      rfl
    · change liftI (colι S i) 1 ∈ _
      rw [liftI_one]
      exact mem_span_labFam 1 ∅
  | cx b₁ b₂ h =>
    refine ⟨WLoc.cnot (b₁, dq i) (b₂, dq i), ⟨fun e => h (congrArg Prod.fst e), rfl, rfl⟩, ?_,
      fun _ => ?_⟩
    · intro w hw
      simp only [WLoc.supp, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [DGate.blk]
    · have e : liftI (colι (DGate.cx b₁ b₂ h).blk i) (DGate.cx b₁ b₂ h).colGate =
          DepthOne.permM (Wire.cnotMap (b₁, dq i) (b₂, dq i)) := liftI_colι_blkCX b₁ b₂ i
      change liftI (colι (DGate.cx b₁ b₂ h).blk i) (DGate.cx b₁ b₂ h).colGate ∈ _
      rw [e]
      exact mem_span_labFam _ ∅

-- SKEL unit=g15.mw_mf size=L route=kinds by slots (locEqG); freshness inside one EC segment
/-- **The measurement-free compiled circuit is a circuit with classical wires** (Gottesman,
Section 15.3.1): there is a circuit with classical wires on the qubits of `compileMF`, with the
record bits as bits, the same input and readout, locations acting on qubits of the locations of
`compileMF`, whose labelled Kraus operators span the Kraus operators of `compileMF`. -/
theorem exists_wspec_compileMF : ∃ Ws : WSpec (B × ECQ2) (D.n1G ECGad.mf) Out,
    (∀ x, Ws.bit x = mfBit x.2) ∧ Ws.input = D.compileMF.input ∧ Ws.read = D.compileMF.read ∧
      (∀ p, Ws.supp p ⊆ D.blk1MF p) ∧
        ∀ p, KFam.SpanLE (D.compileMF.gate p) (Ws.kind p).fam := by
  sorry

/-- **The measurement-free compiled circuit as a circuit with classical wires.** -/
noncomputable def wMF : WSpec (B × ECQ2) (D.n1G ECGad.mf) Out :=
  Classical.choose D.exists_wspec_compileMF

theorem wMF_bit (x : B × ECQ2) : D.wMF.bit x = mfBit x.2 :=
  (Classical.choose_spec D.exists_wspec_compileMF).1 x

theorem wMF_input : D.wMF.input = D.compileMF.input :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.1

theorem wMF_read : D.wMF.read = D.compileMF.read :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.1

theorem wMF_supp_subset (p : Fin (D.n1G ECGad.mf + 2)) : D.wMF.supp p ⊆ D.blk1MF p :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.2.1 p

/-- Every Kraus operator of a location of the measurement-free compiled circuit is a
combination of the labelled Kraus operators of the location of the circuit with classical
wires. -/
theorem spanLE_wMF (p : Fin (D.n1G ECGad.mf + 2)) :
    KFam.SpanLE (D.compileMF.gate p) (D.wMF.kind p).fam :=
  (Classical.choose_spec D.exists_wspec_compileMF).2.2.2.2 p

/-- **The measurement-free compiled circuit and its description with classical wires have the
same ideal outcome distribution**: the labels of the classical data dephase nothing that the
readout sees. -/
theorem ideal_wMF [DecidableEq Out] : D.compileMF.ideal = D.wMF.circuit.ideal :=
  ChCircuit.ideal_eq_of_spanLE D.wMF_input.symm D.wMF_read.symm D.spanLE_wMF D.wMF.isClassical

end GSpec

end CompiledEC

end HilbertMB
