/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Extraction.Rows

/-!
# The two resident candidate lanes around an extraction CNOT

All post-factory candidate operations keep their original bank. A conversion
fault follows the intended basis change on the selected lane. The disabled
slot precedes the enabled CNOT exactly when backup is selected.
-/

open Matrix Steane713.Ancilla Steane713.Syndrome.CNOT Steane713.Syndrome.PauliHistory
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.Extraction

inductive Pin
  | gateData | gateAncilla | convert | disabled | spare | readout
  deriving DecidableEq

instance : Fintype Pin := ⟨{.gateData, .gateAncilla, .convert, .disabled, .spare, .readout},
  fun t => by cases t <;> decide⟩

/-- Relative gate families can have different labels for the two controller settings. -/
structure Labels where
  value : Pin → Bool → Label
  phase : Pin → Bool → Wire → ZMod 4 := 0

instance : CoeFun Labels (fun _ => Pin → Bool → Label) := ⟨Labels.value⟩
instance : Zero Labels := ⟨⟨0,0⟩⟩

def Labels.operator (f : Labels) (t : Pin) (b : Bool) := signed (f t b) (f.phase t b)

def Pin.site (t : Pin) (bank : Bool) (j : Wire) : Layout.Site := match t with
  | .gateData | .gateAncilla => .enabled j
  | .convert => .convert (.candidate bank) j
  | .disabled => .disabledWait (.candidate bank) j
  | .spare => .enabledSpareWait j
  | .readout => .read (.candidate bank) j

def pre (f : Labels) (b : Bool) : Pauli Wire :=
  (if b then f.operator .disabled b else 1) * f.operator .convert b

def post (f : Labels) (b : Bool) : Pauli Wire :=
  f.operator .readout b * (if b then 1 else f.operator .disabled b)

def spareWord (f : Labels) (b : Bool) : Pauli Wire :=
  let j := !b
  let inactive := f.operator .disabled j
  let other := f.operator .spare j
  f.operator .readout j *
    ((if b then other * inactive else inactive * other) * f.operator .convert j)

def propagatedData : Axis → Pauli Wire → Pauli Wire
  | .bit, A => Pauli.ofZ A.z
  | .phase, A => Pauli.ofX A.x

def dataWord (f : Labels) (a : Axis) (b : Bool) :=
  f.operator .gateData b * propagatedData a (pre f b)

def candidateWord (f : Labels) (b : Bool) := post f b * (f.operator .gateAncilla b * pre f b)

theorem pair_mul (D A E B : Pauli Wire) (u : State) :
    errorOp D A (errorOp E B u) = errorOp (D*E) (A*B) u := by
  change Pauli.toMatrix (Gadget.twoBlockPauli (D,A)) *ᵥ
    (Pauli.toMatrix (Gadget.twoBlockPauli (E,B)) *ᵥ u) = _
  change _ = Pauli.toMatrix (Gadget.twoBlockPauli ((D*E),(A*B))) *ᵥ u
  rw [show ((D*E),(A*B)) = (D,A) * (E,B) from rfl, map_mul, map_mul, mulVec_mulVec]

/-- A pre-coupling Pauli on the selected ancilla can propagate back onto data. -/
theorem pre_gate (a : Axis) (A : Pauli Wire) (u : State) :
    gate a *ᵥ errorOp 1 A u = errorOp (propagatedData a A) A (gate a *ᵥ u) := by
  let T := Gadget.twoBlockPauli (1,A)
  cases a with
  | bit =>
    have eq : PauliAut.transversalCNOT Wire T = Gadget.twoBlockPauli (Pauli.ofZ A.z,A) := by
      ext ⟨b,i⟩
      · cases b <;> simp [T, PauliAut.transversalCNOT, Pauli.transversalCNOTFun]
      · cases b <;> simp [T, PauliAut.transversalCNOT, Pauli.transversalCNOTFun]
      · simp [T, PauliAut.transversalCNOT, Pauli.transversalCNOTFun]
    change U *ᵥ (Pauli.toMatrix T *ᵥ u) = _
    rw [mulVec_mulVec, Clifford.transversalCNOT_mul_toMatrix, eq, ← mulVec_mulVec]
    rfl
  | phase =>
    have eq : Gadget.transversalCNOTRevAut Wire T = Gadget.twoBlockPauli (Pauli.ofX A.x,A) := by
      ext ⟨b,i⟩
      · cases b <;> simp [T, Gadget.transversalCNOTRevAut, Gadget.transversalCNOTRevFun]
      · cases b <;> simp [T, Gadget.transversalCNOTRevAut, Gadget.transversalCNOTRevFun]
      · simp [T, Gadget.transversalCNOTRevAut, Gadget.transversalCNOTRevFun]
    change Gadget.transversalCNOTRev Wire *ᵥ (Pauli.toMatrix T *ᵥ u) = _
    rw [mulVec_mulVec, Gadget.transversalCNOTRev_mul_toMatrix, eq, ← mulVec_mulVec]
    rfl

/-- Execute conversion and any pre-CNOT wait, the physical oriented CNOT layer,
its labelled pair matrices, and the remaining selected-candidate operations. -/
noncomputable def coupled (f : Labels) (a : Axis) (b : Bool) (u : State) : State :=
  errorOp 1 (post f b) ((pairLayer (f .gateData b) (f .gateAncilla b)
    (f.phase .gateData b) (f.phase .gateAncilla b)).mulVecLin
    (gate a *ᵥ errorOp 1 (pre f b) u))

theorem coupled_eq (f : Labels) (a : Axis) (b : Bool) (u : State) :
    coupled f a b u = errorOp (dataWord f a b) (candidateWord f b) (gate a *ᵥ u) := by
  rw [coupled, pairLayer_eq, pre_gate a (pre f b)]
  change errorOp 1 (post f b) (errorOp (f.operator .gateData b) (f.operator .gateAncilla b)
    (errorOp _ _ _)) = _
  rw [pair_mul (f.operator .gateData b) (f.operator .gateAncilla b) (propagatedData a (pre f b))
      (pre f b), pair_mul 1 (post f b), one_mul]
  rfl

end Steane713.Syndrome.Extraction
