/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepReset

/-! # One attempted preparation in either Pauli basis

The candidate stays on its physical wires for a final parallel layer. Each
wire undergoes H for an X-basis preparation, or an idle for a Z-basis one.
Its signed Pauli label acts after that operation. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.QIC Steane713.Ancilla.FactoryHistory
open Steane713.Syndrome Steane713.Syndrome.Extraction

namespace Steane713.Ancilla.Preparation

structure Seed where
  history : History
  finish : BareRead.Bank

abbrev Site := Location ⊕ Wire

def finishSites (v : BareRead.Bank) : Finset Wire := univ.filter fun i => v i ≠ 1

def Seed.path (v : Seed) : Finset Site := v.history.charged.disjSum (finishSites v.finish)

theorem site_count : Fintype.card Site = 248 := by rw [Fintype.card_sum,location_count]; decide

noncomputable def finish (a : Axis) (v : BareRead.Bank) :
    Layer geometry KrausGate (fun _ => F2) (fun _ => F2) :=
  Layer.ofOnsite fun j => KrausFamily.single (Bare.matrix (v j) * BareRead.basis a)

def finishIndex (a : Axis) (v : BareRead.Bank) : (finish a v).Index :=
  ⟨fun s => (notMem_empty _ s.property).elim, fun _ => ()⟩

noncomputable def instrument (a : Axis) (v : Seed) :=
  (resetFactory v.history).comp (Circuit.ofLayer (finish a v.finish))

/-- Each discarded input and verifier word occurs once as a native circuit path. -/
noncomputable def records (a : Axis) (v : Seed) : (instrument a v).Index ≃ Joint × Word :=
  let F := finish a v.finish
  letI : Unique (Circuit.ofLayer F).Index := {
    default := ⟨finishIndex _ _,()⟩
    uniq := fun ⟨p,t⟩ => Sigma.ext (Prod.ext (funext fun s => (notMem_empty _ s.property).elim)
      (funext fun _ => @Subsingleton.elim Unit _ _ _)) (by cases t; rfl) }
  ((resetFactory v.history).compIndexEquiv (Circuit.ofLayer F)).trans
    ((Equiv.prodUnique _ _).trans (resetRecords v.history))

noncomputable def ideal (a : Axis) : Ket := basisMap a zeroKet

@[simp] theorem ideal_zero : ideal .bit = zeroKet := rfl
@[simp] theorem ideal_plus : ideal .phase = plusKet := H_zero

def frame (a : Axis) (v : Seed) : Pauli Wire :=
  BareRead.whole v.finish * inBasis a (representativeOf (candidate v.history))

private theorem finish_run (a : Axis) (v : BareRead.Bank) (p : (finish a v).Index) (d : Ket) :
    (finish a v).kraus KrausGate.ev p *ᵥ d = act (BareRead.whole v) (basisMap a d) := by
  unfold finish at p ⊢
  rw [Layer.kraus_ofOnsite]
  change (piKronecker fun j => Bare.matrix (v j) * BareRead.basis a) *ᵥ d = _
  rw [← piKronecker_mul (fun j => Bare.matrix (v j)) (fun _ : Wire => BareRead.basis a),
    BareRead.signed_matrix, ← mulVec_mulVec]
  cases a
  · simp [BareRead.basis, basisMap, act]
  · rfl

private theorem turn (a : Axis) (P : Pauli Wire) (d : Ket) :
    basisMap a (act P d) = act (inBasis a P) (basisMap a d) := by
  cases a
  · rfl
  · change H *ᵥ (Pauli.toMatrix P *ᵥ d) = _ *ᵥ (H *ᵥ d)
    rw [mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← mulVec_mulVec]
    rfl

/-- Exact branch for arbitrary old data and every verifier record, including rejected ones. -/
theorem instrument_kraus (a : Axis) (v : Seed) (p : (instrument a v).Index) (d : JointKet) :
    let r := records a v p
    (instrument a v).kraus KrausGate.ev p *ᵥ d =
      (d r.1 * weight v.history r.2) • act (frame a v) (ideal a) := by
  let y := (resetFactory v.history).compIndexEquiv (Circuit.ofLayer (finish a v.finish)) p
  change ((resetFactory v.history).comp _).kraus KrausGate.ev p *ᵥ d = _
  have comp := Circuit.kraus_comp KrausGate.ev (resetFactory v.history)
    (Circuit.ofLayer (finish a v.finish)) p
  rw [comp, ← mulVec_mulVec, reset_factory, Circuit.kraus_ofLayer, mulVec_smul,
    output_eq, mulVec_smul, finish_run]
  change _ • _ • act _ (basisMap a (act (candidate v.history) zeroKet)) = _
  rw [← representative_action, turn, ← act_mul, smul_smul]
  rfl

end Steane713.Ancilla.Preparation
