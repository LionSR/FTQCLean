/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePauliEC
import FTQCLean.FT.Threshold.SteanePauliLogical

/-!
# Decoded Pauli histories for the scheduled physical gates

An initial EC acts on an encoded input. Each transversal gate is followed by
one three-round EC on each output. Distinct output banks carry distinct records.
-/

open Matrix Finset QuantumCircuit Steane713.Ancilla
open Steane713.Syndrome.CNOT
open Steane713.Syndrome.HadamardRect (hadamard_encoded)
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.PauliHistory

inductive Stage
  | initial (b : Bool) (f : ECLabel)
  | hadamard (b : Bool) (v : Label) (f : ECLabel)
  | cnot (v w : Label) (f g : ECLabel)

def Stage.Raw : Stage → Type
  | .initial .. | .hadamard .. => ECRaw
  | .cnot .. => ECRaw × ECRaw

instance (u : Stage) : Fintype u.Raw := by cases u <;> dsimp [Stage.Raw] <;> infer_instance

noncomputable def Stage.branch : (u : Stage) → u.Raw → EndPair
  | .initial b f, r => bankMap b (ec f r)
  | .hadamard b v f, r => bankMap b ((ec f r).comp
      ((Pauli.toMatrix (pauli v) * H).mulVecLin))
  | .cnot v w f g, r => (blocks (ec f r.1) (ec g r.2)).comp
      ((errorOp (pauli v) (pauli w)).comp U.mulVecLin)

theorem hadamard_physical (b : Bool) (v : Label) (f : ECLabel) (r : ECRaw)
    (k : (hLayer v).Index) : (Stage.hadamard b v f).branch r =
      bankMap b ((ec f r).comp ((hLayer v).kraus KrausGate.ev k).mulVecLin) := by
  rw [hLayer_kraus]; rfl

theorem cnot_physical (v w : Label) (f g : ECLabel) (r : ECRaw × ECRaw)
    (k : (cxLayer v w).Index) : (Stage.cnot v w f g).branch r =
      (blocks (ec f r.1) (ec g r.2)).comp
        (CNOT.reindex ((cxLayer v w).kraus KrausGate.ev k)).mulVecLin := by
  rw [cxLayer_kraus]; rfl

def Stage.logical : Stage → Option Logical
  | .initial .. => none
  | .hadamard b v _ => some (.h b ⟨residual v,residual_code v⟩)
  | .cnot v w .. => some (.cx ⟨residual v,residual_code v⟩ ⟨residual w,residual_code w⟩)

noncomputable def Stage.amp : (u : Stage) → u.Raw → ℂ
  | .initial _ f, r => ecAmp f (labelSector 0) r
  | .hadamard _ v f, r => ecAmp f (labelSector v) r
  | .cnot v w f g, r => ecAmp f (labelSector v) r.1 * ecAmp g (labelSector w) r.2

theorem Stage.amp_mass (u : Stage) : ∑ r, Complex.normSq (u.amp r) = 1 := by
  cases u with
  | initial | hadamard => exact ec_mass _ _
  | cnot => exact product_mass _ _ (ec_mass _ _) (ec_mass _ _)

private theorem block_on_code (A B C D : EndBlock) (a b : ℂ)
    (ha : ∀ x ∈ code.codeSpace, A x = a • C x)
    (hb : ∀ y ∈ code.codeSpace, B y = b • D y) {d : State} (hd : d ∈ Encoded) :
    blocks A B d = (a*b) • blocks C D d := by
  apply encoded_ext (blocks A B) ((a*b) • blocks C D) _ hd
  intro x hx y hy
  rw [blocks_product, LinearMap.smul_apply, blocks_product, ha x hx, hb y hy]
  funext t
  simp only [tensorBlock, Pi.smul_apply, smul_eq_mul]
  ring

private theorem bank_on_code (side : Bool) (A C : EndBlock) (a : ℂ)
    (ha : ∀ x ∈ code.codeSpace, A x = a • C x) {d : State} (hd : d ∈ Encoded) :
    bankMap side A d = a • bankMap side C d := by
  have ident (x : Ket) (_ : x ∈ code.codeSpace) : (LinearMap.id : EndBlock) x = (1 : ℂ) • x :=
    (one_smul _ _).symm
  cases side
  · simpa only [bankMap, Bool.false_eq_true, ite_false, mul_one] using
      block_on_code A .id C .id a 1 ha ident hd
  · simpa only [bankMap, ite_true, one_mul] using block_on_code .id A .id C 1 a ident ha hd

set_option maxRecDepth 4000 in
private theorem pair_shift (v w : Label) (f g : ECLabel) (rc rt : ECRaw)
    {d : State} (hd : d ∈ Encoded) :
    blocks (ec f rc) (ec g rt) (errorOp (pauli v) (pauli w) d) =
      (ecAmp f (labelSector v) rc * ecAmp g (labelSector w) rt) •
        errorOp (residual v) (residual w) d := by
  apply encoded_ext ((blocks (ec f rc) (ec g rt)).comp (errorOp (pauli v) (pauli w)))
    ((ecAmp f (labelSector v) rc * ecAmp g (labelSector w) rt) •
      errorOp (residual v) (residual w)) _ hd
  intro x hx y hy
  simp only [LinearMap.comp_apply, error_product, blocks_product, LinearMap.smul_apply,
    ec_shift f rc v hx, ec_shift g rt w hy]
  funext t
  simp only [tensorBlock, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 4000 in
theorem Stage.transfer (u : Stage) (r : u.Raw) {d : State} (hd : d ∈ Encoded) :
    u.branch r d = u.amp r • ((u.logical.map Logical.run).getD LinearMap.id) d := by
  cases u with
  | initial b f =>
    have h (x : Ket) (hx : x ∈ code.codeSpace) : ec f r x = ecAmp f (labelSector 0) r • x := by
      simpa only [show pauli 0 = 1 from rfl, show residual 0 = 1 from by decide, act, map_one,
        one_mulVec] using ec_shift f r 0 hx
    have eq : bankMap b LinearMap.id = LinearMap.id := by cases b <;> exact blocks_id
    change bankMap b (ec f r) d = ecAmp f (labelSector 0) r • d
    simpa only [eq, LinearMap.id_apply] using bank_on_code b _ LinearMap.id _ h hd
  | hadamard b v f =>
    apply bank_on_code b _ _ _ _ hd
    intro x hx
    change ec f r ((Pauli.toMatrix (pauli v) * H) *ᵥ x) = _
    rw [← mulVec_mulVec]
    exact ec_shift _ _ _ (hadamard_encoded hx)
  | cnot v w f g =>
    obtain ⟨rc,rt⟩ := r
    simpa only [Stage.branch, Stage.logical, Stage.amp, Option.map_some, Option.getD_some,
      Logical.run, LinearMap.comp_apply, Matrix.mulVecLin_apply] using
      pair_shift v w f g rc rt (logical_encoded hd)

/-- A leading raw EC can pass gates on the other bank of a resident schedule,
including faulty H columns. This is an operator identity on the joint data. -/
theorem ec_crossing (b : Bool) (f : ECLabel) (r : ECRaw) (L : EndBlock) :
    Commute (bankMap b (ec f r)) (bankMap (!b) L) :=
  (show Commute (bankMap (!b) L) (bankMap b (ec f r)) from separate_banks b _ _).symm

end Steane713.Syndrome.PauliHistory
