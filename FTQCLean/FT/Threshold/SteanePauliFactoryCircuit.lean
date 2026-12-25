/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePauliEC

/-!
# Verifier fault blocks in the native Steane factory

The Pauli factors are part of the final detector location. The extra matrix
in the Kraus product represents those insertions at the existing read clock.
-/

open Matrix Finset QuantumCircuit Steane713.Ancilla Steane713.Ancilla.QIC
open Steane713.Syndrome.Layout Steane713.Syndrome.Layout.ThreeRound
open scoped Kronecker

namespace Steane713.Syndrome.PauliHistory

private noncomputable def detectorOp (v : Label) (i : Wire) : Matrix Cell Cell ℂ :=
  (1 : Matrix F2 F2 ℂ) ⊗ₖ localMatrix (v.1 i) (v.2 i)

private noncomputable def noisyDetector (v : Label) (i : Wire) : KrausFamily Cell F2 :=
  ⟨F2, fun b => detector.op b * detectorOp v i⟩

noncomputable def readLayer (v : Label) : Layer geometry KrausGate PairSystem (fun _ => F2) :=
  Layer.ofOnsite (noisyDetector v)

private theorem readLayer_matrix (v : Label) (k : (readLayer v).Index) :
    (readLayer v).kraus KrausGate.ev k =
      measureLayer.kraus KrausGate.ev k * piKronecker (detectorOp v) := by
  rw [show (readLayer v).kraus KrausGate.ev k = _ from
    Layer.kraus_ofOnsite (Γ := geometry) KrausGate.ev (noisyDetector v) k,
    show measureLayer.kraus KrausGate.ev k = _ from
    Layer.kraus_ofOnsite (Γ := geometry) KrausGate.ev (fun _ => detector) k]
  exact (Matrix.piKronecker_mul (fun i => detector.op (raw k i)) (detectorOp v)).symm

/-- All seven fault factors are fused into the existing destructive readout layer. -/
noncomputable def detectorCircuit (v : Label) : QuantumCircuit.Circuit geometry KrausGate
    (fun _ => Unit) (fun _ => F2) :=
  .step init fun _ => (schedule (clocks .ideal)).comp (.ofLayer (readLayer v))

noncomputable def detectorRecord (v : Label) (p : (detectorCircuit v).Index) : Word :=
  raw (((schedule (clocks .ideal)).compIndexEquiv (.ofLayer (readLayer v)) p.2).2.1)

noncomputable def detectorPath (v : Label) (m : Word) : (detectorCircuit v).Index :=
  ⟨initIndex, ((schedule (clocks .ideal)).compIndexEquiv (.ofLayer (readLayer v))).symm
    ⟨scheduleIndex _, ⟨measureIndex m, ()⟩⟩⟩

@[simp] theorem detectorRecord_path (v : Label) (m : Word) :
    detectorRecord v (detectorPath v m) = m := by
  simp only [detectorRecord, detectorPath, Equiv.apply_symm_apply]
  rfl

/-- There is precisely one path per seven-bit verifier record. In particular the
amplitude formula does not hide any multiplicity of Kraus paths. -/
noncomputable def detectorEquiv (v : Label) : (detectorCircuit v).Index ≃ Word where
  toFun := detectorRecord v
  invFun := detectorPath v
  right_inv := detectorRecord_path v
  left_inv p := by
    obtain ⟨i,p⟩ := p
    have hi : i = initIndex := Prod.ext
      (funext fun b => (Finset.notMem_empty _ b.property).elim)
      (funext fun _ => @Subsingleton.elim Unit _ _ _)
    subst i
    apply congrArg (Sigma.mk initIndex)
    apply ((schedule (clocks .ideal)).compIndexEquiv (.ofLayer (readLayer v))).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext (scheduleIndex_unique _ _).symm
    let k := (((schedule (clocks .ideal)).compIndexEquiv (.ofLayer (readLayer v))) p).2
    change (⟨measureIndex (raw k.1), ()⟩ : (Circuit.ofLayer (readLayer v)).Index) = k
    obtain ⟨r,t⟩ := k
    have he : measureIndex (raw r) = r := Prod.ext
      (funext fun b => (Finset.notMem_empty _ b.property).elim) (funext fun _ => rfl)
    exact Sigma.ext he (by cases t; rfl)

theorem detector_kraus (v : Label) (p : (detectorCircuit v).Index) :
    ((detectorCircuit v).kraus KrausGate.ev p).col (fun _ => ()) = detectorFactory v
      (detectorRecord v p) := by
  let body := schedule (clocks .ideal)
  let last := Circuit.ofLayer (readLayer v)
  let q := body.compIndexEquiv last p.2
  have body_run : Runs (clocks .ideal) (product vacuum vacuum) (product zeroKet zeroKet) := by
    simpa only [clocks, couple_ideal] using prepare_zero.append (checks_run univ _)
  change (_ * init.kraus KrausGate.ev p.1).col _ = _
  rw [Matrix.col_mul_eq_mulVec_col, init_ket, Circuit.kraus_comp KrausGate.ev body last,
    ← Matrix.mulVec_mulVec, Circuit.kraus_ofLayer, readLayer_matrix, ← Matrix.mulVec_mulVec,
    measure_run q.2.1]
  change read (raw q.2.1) (piKronecker (detectorOp v) *ᵥ (body.kraus KrausGate.ev q.1 *ᵥ _)) = _
  rw [body_run q.1, show piKronecker (detectorOp v) = _ from
    onsite_banks (fun _ => 1) (fun i => localMatrix (v.1 i) (v.2 i)), banks_product,
    columns_matrix, Matrix.piKronecker_one, one_mulVec, detectorFactory_eq]
  funext x
  exact mul_comm ..

theorem half_ideal (a : Axis) (r : HalfRaw) (d : Ket) :
    half 0 a r d = Event.ideal.consume a (halfRecord r) d := by
  rw [Event.refines]
  simp only [Event.used, Used.run, idealCheck, LinearMap.smul_apply, Event.coeff,
    Event.spectator, idealBranch_eq, Pi.smul_apply, smul_eq_mul, smul_smul, half, factor,
    verifier, Pi.zero_apply, show pauli 0 = 1 from rfl, act, map_one, one_mulVec]
  apply congrArg (fun z : ℂ => z • dataMap a _ (ancilla a) d)
  unfold Record.used Record.spare
  cases h : (halfRecord r).port <;> simp [halfRecord] <;> ring

/-- The zero history reproduces the existing scheduled three-round physical map at
every raw transcript. Records with inconsistent reports appear on both sides. -/
theorem ec_ideal (r : ECRaw) (d : Ket) :
    ec 0 r d = (transcript r).branch .ideal d := by
  rw [Hadamard.Transcript.branch_apply]
  simp only [ec, roundMap, LinearMap.comp_apply, Pi.zero_apply, half_ideal, transcript,
    ThreeRound.Circuit.run, evaluate, RoundFault.run, RoundFault.phaseEvent, RoundFault.bitEvent]
  rfl

end Steane713.Syndrome.PauliHistory
