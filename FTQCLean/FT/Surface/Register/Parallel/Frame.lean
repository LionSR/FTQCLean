/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelPhase
import FTQCLean.FT.Counting.LatticeSurgery.SurfaceSeamParallelThreshold
import FTQCLean.FT.Surface.Register
import FTQCLean.FT.Surface.Trellis.Scan.Charge
import FTQCLean.FT.Surface.Trellis.Scan.Projector

/-!
# Outgoing frames for a native parallel Z scan supplemented by X checks

This merge uses the actual parallel CNOT, wait, preparation and readout
branches for every inherited and seam Z check. Between scans it performs
projective merged X checks with noisy reports. Additional Z faults at this
boundary, bridge readout errors and final patch Paulis are charged. The
two terminal syndrome reads and the classical decoding are ideal.

The Pauli signs of the native scan give a unit scalar independent of the
input and the reported outcomes. This identifies the native operator with
the operator of the existing split decoder up to that scalar.
-/

open Finset Matrix SurfaceComputation ZFrame
open Toric.Extraction (sign_add)
open LatticeSurgery.Seam.Noise (DataBits bridgeRead)
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

/-- The phase relative to the phenomenological X and Z operators has unit
modulus and is independent of the input vector and of the measurement. -/
theorem measured_factor (fs : List (Mark m)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ s : Word m,
      measured fs s = c • (Time.observe (s + (curSum fs + surfaceMergeHZ m *ᵥ dataSum fs)) *
        (zph (phaseMask fs) * shift (dataSum fs))) := by
  obtain ⟨c, hc, h⟩ := measured_entry fs
  refine ⟨c * F2.sign ℂ (phaseMask fs ⬝ᵥ dataSum fs), by simp [F2.sign, hc], fun s => ?_⟩
  have eq : measured fs s =
      c • (Time.observe (s + (curSum fs + surfaceMergeHZ m *ᵥ dataSum fs)) *
        (shift (dataSum fs) * zph (phaseMask fs))) := by
    rw [← Matrix.mul_assoc, shift, transport, GenPauli.ofX_x, add_assoc, add_assoc,
      F2.vec_add_self, add_zero]
    ext y x
    rw [h, Matrix.smul_apply, smul_eq_mul, zph_eq, Matrix.mul_diagonal, serial_diag,
      Matrix.mul_diagonal, Pauli.toMatrix_apply]
    simp only [GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase,
      zero_dotProduct, ZMod.val_zero, pow_zero, mul_one]
    have e : surfaceMergeHZ m *ᵥ x = s + curSum fs ↔ s = surfaceMergeHZ m *ᵥ x + curSum fs := by
      constructor <;> rintro e <;> rw [e, add_assoc, F2.vec_add_self, add_zero]
    simp only [e]
    split_ifs <;> simp_all only [and_self, not_true_eq_false, mul_one, one_mul, mul_zero, zero_mul]
    all_goals tauto
  rw [eq, shift_mul_zph, Matrix.mul_smul, smul_smul]

/-- Fixed physical locations. The second summand supplies boundary Z faults,
X report flips and the last patch or bridge faults. A terminal patch Pauli
uses one location for both components. -/
abbrev Operation (m T : ℕ) := Place m T ⊕ SplitSlot m T

/-- The extra boundary data and readout faults use the slots of the split
decoder. A final X acts on an outgoing patch after Pauli-frame update. -/
structure Faults (m T : ℕ) where
  scan : History m T
  extra : SplitSlot m T → F2
  terminal : Early.Word m

/-- All classical records, including the two perfect terminal syndromes. -/
structure Record (m T : ℕ) where
  o : Time.Tape m T
  xo : Fin (T + 1) → SurfaceMergeXCheck m → F2
  t : Fin m → F2
  w : Early.OldWord m
  wx : SurfaceMergeXCheck m → F2

namespace Faults

def terminalSlot (q : Patches m) : SplitSlot m T := .inl (Fin.last (T + 1), .inl q)

/-- The budget is on locations fixed before the path is sampled. Labels
can be correlated between all the sites of the path. -/
def On (f : Faults m T) (Φ : Finset (Operation m T)) : Prop :=
  (∀ i, ∀ a ∈ f.scan i, Sum.inl (i, a.1) ∈ Φ) ∧
  (∀ u, f.extra u ≠ 0 → Sum.inr u ∈ Φ) ∧
  (∀ q, f.terminal q ≠ 0 → Sum.inr (terminalSlot q) ∈ Φ)

noncomputable def xHistory (f : Faults m T) : Time.History m T :=
  { effective f.scan with terminal := f.terminal }

noncomputable def zHistory (f : Faults m T) : SplitSlot m T → F2
  | .inl (j, q) => f.extra (.inl (j, q)) +
      if h : j.val < T + 1 then phaseMask (f.scan ⟨j.val, h⟩) q else 0
  | .inr v => f.extra (.inr v)

theorem zHistory_data (f : Faults m T) (i : Fin (T + 1)) :
    FrameDem.data f.zHistory i.castSucc =
      FrameDem.data f.extra i.castSucc + phaseMask (f.scan i) := by
  funext q
  simp [FrameDem.data, zHistory, Fin.is_le]

theorem zHistory_last (f : Faults m T) :
    FrameDem.data f.zHistory (Fin.last (T + 1)) = FrameDem.data f.extra (Fin.last (T + 1)) := by
  funext q
  simp [FrameDem.data, zHistory]

/-- One round uses the recorded physical matrix, then a phase fault and
a merged X-check measurement with noisy reports. -/
noncomputable def roundOp (f : Faults m T) (r : Record m T) (i : Fin (T + 1)) :=
  xMeas (surfaceMergeHX m) (r.xo i + FrameDem.flip f.extra i) *
    (zph (FrameDem.data f.extra i.castSucc) * measured (f.scan i) (r.o i))

noncomputable def scans (f : Faults m T) (r : Record m T) (i : Fin (T + 1)) :=
  Fin.induction (motive := fun _ => Matrix (DataBits m) (Early.Word m) ℂ)
    (f.roundOp r 0 * attach m)
    (fun j A => f.roundOp r j.succ * A) i

/-- Native parallel scans, the physical bridge read and the recorded frame. -/
noncomputable def split (f : Faults m T) (r : Record m T) :=
  shift f.terminal * (Pauli.toMatrix (Split.frame r.t) * (bridgeRead r.t *
    (zph (FrameDem.data f.extra (Fin.last (T + 1))) * f.scans r (Fin.last T))))

private theorem round_factor (f : Faults m T) (i : Fin (T + 1)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (r : Record m T) (A : Matrix (DataBits m) (Early.Word m) ℂ),
      f.roundOp r i * A = c • (xMeas (surfaceMergeHX m) (r.xo i + FrameDem.flip f.zHistory i) *
        (Time.observe (r.o i + f.xHistory.flip i) *
          (zph (FrameDem.data f.zHistory i.castSucc) * (shift (f.xHistory.data i) * A)))) := by
  obtain ⟨c, hc, eq⟩ := measured_factor (f.scan i)
  refine ⟨c, hc, fun r A => ?_⟩
  rw [roundOp, eq, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, zHistory_data,
    zph_add, ← Matrix.mul_assoc (zph _), ← Time.observe_zph]
  simp only [Matrix.mul_assoc]
  rfl

theorem scans_factor (f : Faults m T) (i : Fin (T + 1)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ r : Record m T,
      f.scans r i = c • Time.throughZ f.xHistory f.zHistory r.o r.xo i := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨c, hc, eq⟩ := f.round_factor 0
    exact ⟨c, hc, fun r => eq r (attach m)⟩
  | succ j ih =>
    obtain ⟨c, hc, prev⟩ := ih
    obtain ⟨a, ha, eq⟩ := f.round_factor j.succ
    refine ⟨c * a, by simp [hc, ha], fun r => ?_⟩
    change f.roundOp r j.succ * f.scans r j.castSucc = _
    rw [prev, Matrix.mul_smul, eq, smul_smul]
    rfl

theorem split_factor (f : Faults m T) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ r : Record m T,
      f.split r = c • Time.finishedZ f.xHistory f.zHistory r.o r.xo r.t := by
  obtain ⟨c, hc, eq⟩ := f.scans_factor (Fin.last T)
  refine ⟨c, hc, fun r => ?_⟩
  rw [split, eq, Time.finishedZ, zHistory_last]
  simp only [Matrix.mul_smul]
  rfl


/-- Minimum-weight correction uses the reported tape and the two final
syndromes. Neither the decoder nor the ideal operation reads a fault label. -/
noncomputable def corrected (f : Faults m T) (r : Record m T) :=
  zFrameKraus (Frontier.split m T).decoder r.xo r.wx *
    (frameKraus (Frontier.inherited m T).decoder r.o r.w * f.split r)

/-- A failure of any minimum-weight parity choice, of the outgoing X frame, or of the outgoing Z
frame. This predicate is independent of the input state and transcript. -/
def Fails (f : Faults m T) : Prop :=
  Frontier.AtRisk f.xHistory ∨
  FrameFails (Frontier.inherited m T).decoder (Time.Detector.pack f.xHistory) ∨
  SplitFails (Frontier.split m T).decoder f.zHistory

/-- Compatibility with the former detector reference on every good branch. -/
theorem corrected_law (f : Faults m T) (good : ¬ f.Fails) (r : Record m T) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace, f.corrected r *ᵥ ψ =
      κ • (Split.parityProj m (Time.Detector.localDecode r.o) *ᵥ ψ) := by
  simp only [Fails, not_or] at good
  obtain ⟨c, _, eq⟩ := f.split_factor
  obtain ⟨k, law⟩ := mergeSplit_law .detector (Frontier.inherited m T).decoder
    (f := Time.Detector.pack f.xHistory) (Frontier.split m T).minimum.1
    (Frontier.legacy good.1) good.2.1 good.2.2 r.o r.xo r.t r.w r.wx
  refine ⟨c * k, fun ψ hψ => ?_⟩
  rw [Time.Detector.history_pack] at law
  rw [corrected, eq, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mulVec, law ψ hψ,
    smul_smul]
  rfl

/-- The scalar is shared by all columns of a joint state with a reference. -/
theorem corrected_reference {R : Type} (f : Faults m T) (good : ¬ f.Fails)
    (r : Record m T) (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) :
    ∃ κ : ℂ, f.corrected r * Ψ =
      κ • (Split.parityProj m (Time.Detector.localDecode r.o) * Ψ) := by
  obtain ⟨κ, law⟩ := f.corrected_law good r
  exact ⟨κ, Matrix.ext fun y j => congrFun (law (Ψ.col j) (enc j)) y⟩

/-- The active parity selector consumes one report at a time. -/
theorem stream_law (f : Faults m T) (good : ¬ f.Fails) (r : Record m T) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace, f.corrected r *ᵥ ψ =
      κ • (Split.parityProj m (Frontier.label r.o) *ᵥ ψ) := by
  simp only [Fails, not_or] at good
  obtain ⟨c, _, eq⟩ := f.split_factor
  obtain ⟨k, law⟩ := Frontier.projector (Frontier.inherited m T).decoder
    (f := Time.Detector.pack f.xHistory) (Frontier.split m T).minimum.1
    (Frontier.safe good.1) good.2.1 good.2.2 r.o r.xo r.t r.w r.wx
  refine ⟨c * k, fun ψ hψ => ?_⟩
  rw [Time.Detector.history_pack] at law
  rw [corrected, eq, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mulVec, law ψ hψ,
    smul_smul]

/-- The scalar is shared by all columns of a joint state with a reference. -/
theorem stream_reference {R : Type} (f : Faults m T) (good : ¬ f.Fails)
    (r : Record m T) (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) :
    ∃ κ : ℂ, f.corrected r * Ψ =
      κ • (Split.parityProj m (Frontier.label r.o) * Ψ) := by
  obtain ⟨κ, law⟩ := f.stream_law good r
  exact ⟨κ, Matrix.ext fun y j => congrFun (law (Ψ.col j) (enc j)) y⟩

end Faults

/-- The support alone permits a failure, under some allowed marking.
Taking this union inside the event gives one bound valid for every label. -/
def Uncorrectable (Φ : Finset (Operation m T)) : Prop :=
  ∃ f : Faults m T, f.On Φ ∧ f.Fails

variable {Ω : Type*}

/-- The native merge and both frame corrections as a step on a pair of
patches. The next step may depend on the classical records. -/
noncomputable def correctedStep (f : Ω → Faults m T) (r : Ω → Record m T) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := (f ω).corrected (r ω)
  ideal ω := Split.parityProj m (Frontier.label (r ω).o)
  fails ω := (f ω).Fails
  needs _ := True
  law ω good _ := (f ω).stream_law good (r ω)
  maps _ _ h := Split.projected_mem _ h

end LatticeSurgery.Seam.Parallel
