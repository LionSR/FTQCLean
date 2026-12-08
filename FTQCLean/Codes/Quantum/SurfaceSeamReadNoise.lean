/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamRepeat

/-!
# Target Paulis immediately before each repeated seam read

Contract each actual noisy target read with its Pauli before multiplying
the branch matrices. Its X part changes the word, and its Z part and Pauli
phase contribute a scalar of norm one. Additional classical report flips
are permitted. No data, bridge read, or feedback faults occur here.
-/

open Finset Matrix QuantumCircuit
open Toric.Extraction (bitSign)
open LatticeSurgery.Seam.Split (frame)

namespace LatticeSurgery.Seam.Noise

variable {m T : ℕ}

structure ReadFault (m : ℕ) where
  target : Pauli (Row m)
  report : Rows m

def ReadFault.flip (f : ReadFault m) := f.report + f.target.x
def ReadFault.amplitude (f : ReadFault m) (s : Rows m) :=
  Complex.I ^ f.target.phase.val * bitSign (f.target.z ⬝ᵥ (s + f.flip))

private theorem norm_amplitude (f : ReadFault m) (s : Rows m) : ‖f.amplitude s‖ = 1 := by
  simp [ReadFault.amplitude,bitSign]

noncomputable def ReadFault.bra (f : ReadFault m) (s : Rows m) :=
  readK (s + f.report) * Pauli.toMatrix
    (⟨Sum.elim f.target.x 0,Sum.elim f.target.z 0,f.target.phase⟩ : Pauli (Wire m))

theorem ReadFault.bra_eq (f : ReadFault m) (s : Rows m) :
    f.bra s = f.amplitude s • readK (s + f.flip) := by
  simpa only [ReadFault.bra,ReadFault.amplitude,ReadFault.flip,add_assoc] using
    terminal_target_pauli f.target (s + f.report)

private noncomputable def firstRead (f : ReadFault m) (s : Rows m) :=
  f.bra s * (gateK m .lower * (gateK m .upper * (gateK m .right * (gateK m .left * prepK m))))

private theorem firstRead_eq (f : ReadFault m) (s : Rows m) :
    firstRead f s = f.amplitude s • ideal (s+f.flip) := by
  rw [firstRead,ReadFault.bra_eq,Matrix.smul_mul,← ideal_factors]

private noncomputable def nextRead (f : ReadFault m) (s : Rows m) :=
  (f.bra s * (interactions m).kraus KrausGate.ev
    ⟨layerIndex .left,layerIndex .right,layerIndex .upper,layerIndex .lower,()⟩) * freshK m

private theorem nextRead_eq (f : ReadFault m) (s : Rows m) :
    nextRead f s = f.amplitude s • reread (s+f.flip) := by
  rw [nextRead,ReadFault.bra_eq,Matrix.smul_mul,Matrix.smul_mul]
  rfl

private abbrev Shots (m : ℕ) := List (ReadFault m × Rows m)

private noncomputable def nextReads (ss : Shots m) (A : Matrix (DataBits m) (Patches m → F2) ℂ) :=
  ss.foldl (fun B z => nextRead z.1 z.2 * B) A

private theorem nextReads_eq (ss : Shots m) (c : ℂ) (A : Matrix (DataBits m) (Patches m → F2) ℂ) :
    nextReads ss (c • A) = ((ss.map (fun z => z.1.amplitude z.2)).prod * c) •
      rereads (ss.map (fun z => z.2+z.1.flip)) A := by
  induction ss generalizing c A with
  | nil => simp [nextReads,rereads]
  | cons z ss ih =>
    change nextReads ss (nextRead z.1 z.2 * (c • A)) = _
    rw [nextRead_eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ih]
    simp only [List.map_cons,List.prod_cons]
    rw [mul_left_comm,← mul_assoc]
    rfl

private def shots (f : Fin (T + 1) → ReadFault m) (s : Fin (T + 1) → Rows m) : Shots m :=
  List.ofFn fun i : Fin T => (f i.succ,s i.succ)

noncomputable def measured (f : Fin (T + 1) → ReadFault m) (s : Fin (T + 1) → Rows m)
    (t : Fin m → F2) := Pauli.toMatrix (frame t) *
  (bridgeRead t * nextReads (shots f s) (firstRead (f 0) (s 0)))

def recordAmplitude (f : Fin (T + 1) → ReadFault m) (s : Fin (T + 1) → Rows m) :=
  ((shots f s).map (fun z => z.1.amplitude z.2)).prod * (f 0).amplitude (s 0)

theorem measured_eq (f : Fin (T + 1) → ReadFault m) (s : Fin (T + 1) → Rows m) (t : Fin m → F2) :
    measured f s t = recordAmplitude f s • repeated (fun i => (f i).flip) s t := by
  rw [measured,firstRead_eq,nextReads_eq,Matrix.mul_smul,Matrix.mul_smul]
  simp [repeated,recordAmplitude,shots,List.map_ofFn,Function.comp_def]

private theorem norm_recordAmplitude (f : Fin (T + 1) → ReadFault m) (s : Fin (T + 1) → Rows m) :
    ‖recordAmplitude f s‖ = 1 := by
  have unit (ss : Shots m) : ‖(ss.map fun z => z.1.amplitude z.2).prod‖ = 1 := by
    induction ss with
    | nil => simp
    | cons z ss ih => simp [norm_amplitude,ih]
  simp [recordAmplitude,unit,norm_amplitude]

open scoped Kronecker in
/-- Actual target-Pauli/read-flip instrument on arbitrary patches and
reference, with row-majority processing and the physical bridge split. -/
theorem measured_channel {R : Type} [Fintype R] [DecidableEq R] (f : Fin (T + 1) → ReadFault m)
    (clean : GoodReads (fun i => (f i).flip)) (b : F2)
    (ρ : Matrix ((Patches m → F2) × R) ((Patches m → F2) × R) ℂ) :
    let mass := fun (A : Matrix (Patches m → F2) (Patches m → F2) ℂ) =>
      (A ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ
    (∑ v : Transcript m T with ∑ r, vote v.1 r = b, mass (measured f v.1 v.2)) =
      mass (Split.parityProj m b) := by
  intro mass
  refine Eq.trans ?_ (voted_channel _ clean b ρ)
  apply sum_congr rfl
  intro v _
  dsimp only [mass]
  rw [measured_eq,smul_kronecker,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  have cancel : recordAmplitude f v.1 * star (recordAmplitude f v.1) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_recordAmplitude]
    norm_num
  rw [cancel,one_smul]

end LatticeSurgery.Seam.Noise
