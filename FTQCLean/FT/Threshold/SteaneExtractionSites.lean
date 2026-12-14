/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitSite
import FTQCLean.FT.Threshold.SteaneExtractionAddresses

/-!
# Physical addresses and the original single-CNOT instrument

A data factor and an ancilla factor on an enabled column are one faulty
physical CNOT. The register matrix agrees with the original two-wire insertion
before contraction in either syndrome basis.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.CNOT
open Steane713.Syndrome.WaitHistory Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)
open scoped Kronecker

namespace Steane713.Syndrome.Extraction

/-- Isolated joint label, on either possible selected bank. -/
def joint (j : Wire) (d c : F2 × F2) (k : ZMod 4) : Labels where
  value t _ := match t with
    | .gateData => (Pi.single j d.1,Pi.single j d.2)
    | .gateAncilla => (Pi.single j c.1,Pi.single j c.2)
    | _ => 0
  phase t _ := if t = .gateData then Pi.single j k else 0

set_option maxRecDepth 4096 in
/-- The QICLean register coordinates and the original physical cell coordinates
give identical action on an arbitrary, possibly entangled, pair of blocks. -/
theorem cells_column (j : Wire) (M : Matrix Cell Cell ℂ) (u : State) :
    cells (column j M u) = pairAt j M (cells u) := by
  have ev (x : Joint) (w : State) : cells w x = w (columns x) := rfl
  funext x
  rw [ev]
  change ((CNOT.reindex (piKronecker (Function.update (fun _ : Wire => 1) j M))) *ᵥ u) (columns x)
      = _
  rw [CNOT.reindex, submatrix_mulVec_equiv]
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm, pairAt, ev] using
    (onsite_slice j M (u ∘ columns) x)

private theorem pair_id (u : State) : errorOp 1 1 u = u := by
  change Pauli.toMatrix (Gadget.twoBlockPauli (1 : Pauli Wire × Pauli Wire)) *ᵥ u = _
  rw [map_one, map_one, one_mulVec]

private theorem no_label : signed 0 0 = 1 := by
  ext <;> simp [signed, pauli, xz]

noncomputable def jointMatrix (d c : F2 × F2) (k : ZMod 4) :=
  (Pauli.phaseChar k • localMatrix d.1 d.2) ⊗ₖ localMatrix c.1 c.2

theorem joint_layer (j : Wire) (d c : F2 × F2) (k : ZMod 4) (b : Bool) :
    let f := joint j d c k
    (pairLayer (f .gateData b) (f .gateAncilla b)
      (f.phase .gateData b) (f.phase .gateAncilla b)).mulVecLin = column j (jointMatrix d c k) := by
  dsimp only
  change (CNOT.reindex (piKronecker _)).mulVecLin = (CNOT.reindex (piKronecker _)).mulVecLin
  congr 3
  funext i
  by_cases eq : i = j
  · subst i
    simp [joint, localPauli, jointMatrix]
  · have iden : localMatrix 0 0 = 1 := by ext x y; simp [localMatrix, Matrix.one_apply]
    simp [joint, localPauli, eq, Function.update_of_ne, Pi.single_eq_of_ne, iden]

theorem joint_cells (j : Wire) (d c : F2 × F2) (k : ZMod 4) (a : Axis) (b : Bool) (u : State) :
    cells (coupled (joint j d c k) a b u) = pairAt j (jointMatrix d c k) (cells (gate a *ᵥ u)) := by
  have preId : pre (joint j d c k) b = 1 := by
    cases b <;> simp [pre, Labels.operator, joint, no_label]
  have postId : post (joint j d c k) b = 1 := by
    cases b <;> simp [post, Labels.operator, joint, no_label]
  rw [coupled, preId, postId, pair_id, pair_id, joint_layer, cells_column]

theorem original_coupling (j : Wire) (d c : F2 × F2) (k : ZMod 4) (a : Axis) (b : Bool)
    (m : Word) (x y : Ket) :
    row a m (coupled (joint j d c k) a b (tensorBlock x y)) =
      afterPair a m j (jointMatrix d c k) x y := by
  rw [row_measure, joint_cells]
  rfl

/-- Equality with the complete original single-location branch, including both
factory records, the unused-bank read and the record-selected physical port. -/
theorem coupling_event (j : Wire) (d c : F2 × F2) (k : ZMod 4) (a : Axis) (r : HalfRaw) (x : Ket) :
    instrument ⟨0,0⟩ (joint j d c k) a r x =
      ((Layout.Site.enabled j).event (halfRecord r).port (jointMatrix d c k)).consume
        a (halfRecord r) x := by
  let b := (halfRecord r).port
  let f := joint j d c k
  have clock (cs : List Clock) (y : Ket) : clockRun 0 cs y = y := by
    simpa only [no_clocks, act, map_one, one_mulVec] using clock_run 0 cs 1 y
  have bank (v : Bool) : prepared ⟨0,0⟩ r v = zeroKet ((halfRecord r).verifier v) • zeroKet := by
    simp only [prepared, detectorFactory_eq, Pi.zero_apply, verifier, act,
      show pauli 0 = 1 from rfl, map_one, one_mulVec]
  have quiet : spareWord f b = 1 := by
    cases hb : b <;> simp [f, spareWord, Labels.operator, joint, no_label]
  have tensor (z : ℂ) (y : Ket) : tensorBlock x (z • y) = z • tensorBlock x y := by
    funext t
    simp [tensorBlock, mul_left_comm]
  rw [← resident_eq, resident, clock, clock, Layout.observe_place, ← row_measure, quiet,
    bank, bank, map_smul, basis_ideal, tensor, coupled_eq f a b, mulVec_smul, map_smul, map_smul]
  rw [← coupled_eq f a b, original_coupling, Layout.Event.refines]
  simp only [Layout.Site.event, Layout.Event.used, Layout.Used.run, faulty, Layout.Event.coeff,
    Layout.Event.spectator, idealBranch_eq, act, map_one, one_mulVec, Pi.smul_apply, smul_eq_mul]
  rfl

end Steane713.Syndrome.Extraction
