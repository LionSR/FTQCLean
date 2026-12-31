/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamPropagation

/-!
# Physical locations in a faulty ZZ extraction and ideal split

A history specifies Pauli faults after preparation, either output or both
outputs of a CNOT, free-site waits, and flips of reported Z bits. The
final bridge X readout and its classical feedback are ideal.
-/

open Finset Matrix QuantumCircuit
open Toric.Extraction (sign_add mul_pauli pauli_mul)
open LatticeSurgery.Seam.Split (frame parityProj)

namespace LatticeSurgery.Seam.Noise

variable {m : ℕ}

inductive Fault (m : ℕ) where
  | prepareTarget (r : Row m) (P : Pauli Unit)
  | prepareBridge (i : Fin m) (P : Pauli Unit)
  | waitPatch (q : Patches m) (P : Pauli Unit)
  | gate (b : Link m) (P : Pauli Bool)
  | waitGate (d : Phase) (w : (layer m d).Free) (P : Pauli Unit)
  | report (r : Row m)
  | waitRead (q : Data m) (P : Pauli Unit)

private def atSite {ι : Type} [DecidableEq ι] (i : ι) (P : Pauli Unit) : Pauli ι :=
  ⟨Pi.single i (P.x ()),Pi.single i (P.z ()),P.phase⟩

/-- In the two-output label, false denotes the check target and true the data control. -/
def atGate (b : Link m) (P : Pauli Bool) : Pauli (Wire m) :=
  let embed (v : Bool → F2) : Bits m :=
    Pi.single (.inl (target b)) (v false) + Pi.single (.inr (control b)) (v true)
  ⟨embed P.x,embed P.z,P.phase⟩

private def Fault.prep : Fault m → Pauli (Wire m)
  | .prepareTarget r P => atSite (.inl r) P
  | .prepareBridge i P => atSite (.inr (.inr i)) P
  | .waitPatch q P => atSite (.inr (.inl q)) P
  | _ => 1

private def Fault.after (d : Phase) : Fault m → Pauli (Wire m)
  | .gate b P => if phase b = d then atGate b P else 1
  | .waitGate e w P => if e = d then atSite w.val P else 1
  | _ => 1

private def Fault.data : Fault m → Pauli (Data m)
  | .waitRead q P => atSite q P
  | _ => 1

private def Fault.reportMask : Fault m → Rows m
  | .report r => Pi.single r 1
  | _ => 0

structure Insertions (m : ℕ) where
  prepared : Pauli (Wire m)
  after : Phase → Pauli (Wire m)
  readError : Rows m
  dataIdle : Pauli (Data m)

/-- Locations are grouped by physical layer. Within a layer later entries
multiply on the left, retaining even the phase of coincident insertions. -/
def collect (fs : List (Fault m)) : Insertions m where
  prepared := (fs.map Fault.prep).reverse.prod
  after d := (fs.map (Fault.after d)).reverse.prod
  readError := (fs.map Fault.reportMask).sum
  dataIdle := (fs.map Fault.data).reverse.prod

def schedule := [Phase.left,.right,.upper,.lower]

def frameAfter (h : Insertions m) (ds : List Phase) (P : Pauli (Wire m)) :=
  ds.foldl (fun F d => h.after d * propagate d F) P

noncomputable def runAfter {α : Type} (h : Insertions m) (ds : List Phase)
    (A : Matrix (Bits m) α ℂ) :=
  ds.foldl (fun B d => Pauli.toMatrix (h.after d) * (gateK m d * B)) A

theorem runAfter_pauli {α : Type} (h : Insertions m) (ds : List Phase)
    (P : Pauli (Wire m)) (A : Matrix (Bits m) α ℂ) :
    runAfter h ds (Pauli.toMatrix P * A) = Pauli.toMatrix (frameAfter h ds P) *
      ds.foldl (fun B d => gateK m d * B) A := by
  induction ds generalizing P A with
  | nil => rfl
  | cons d rest ih =>
    have e : ∀ B : Matrix (Bits m) α ℂ, runAfter h (d :: rest) B =
        runAfter h rest (Pauli.toMatrix (h.after d) * (gateK m d * B)) := fun _ => rfl
    rw [e]
    rw [← Matrix.mul_assoc (gateK m d),gate_pauli,Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,ih]
    rfl

def Insertions.finalFrame (h : Insertions m) := frameAfter h schedule h.prepared
def Insertions.flip (h : Insertions m) := h.readError + h.finalFrame.x ∘ Sum.inl
def Insertions.outputPauli (h : Insertions m) := h.dataIdle * remaining h.finalFrame

def Insertions.readSign (h : Insertions m) (s : Rows m) :=
  F2.sign ℂ ((h.finalFrame.z ∘ Sum.inl) ⬝ᵥ (s + h.flip))

noncomputable def faulty (h : Insertions m) (s : Rows m) :=
  Pauli.toMatrix h.dataIdle * (readK (s+h.readError) *
    runAfter h schedule (Pauli.toMatrix h.prepared * prepK m))

/-- Exact branch identity on arbitrary input patches for the physical
insertion model, including surviving Pauli, report displacement and sign. -/
theorem faulty_eq (h : Insertions m) (s : Rows m) : faulty h s = h.readSign s •
    (Pauli.toMatrix h.outputPauli * ideal (s + h.flip)) := by
  unfold faulty
  rw [runAfter_pauli,← Matrix.mul_assoc (readK _),read_pauli,Matrix.smul_mul,Matrix.mul_smul,
    ideal_factors]
  simp only [Insertions.readSign,Insertions.outputPauli,Insertions.flip,Insertions.finalFrame,
    map_mul,schedule,List.foldl_cons,List.foldl_nil,Matrix.mul_assoc,add_assoc]

noncomputable abbrev bridgeRead (t : Fin m → F2) := Split.readOp ((Split.wordEquiv m).symm t)

private theorem bridgeWord (t : Fin m → F2) : Split.word ((Split.wordEquiv m).symm t) = t :=
  (Split.wordEquiv m).apply_symm_apply t

def patchPauli (P : Pauli (Data m)) : Pauli (Patches m) := ⟨P.x ∘ Sum.inl,P.z ∘ Sum.inl,P.phase⟩

/-- Contract the surviving data Pauli with the actual bridge X bras. -/
theorem bridgeRead_pauli (t : Fin m → F2) (P : Pauli (Data m)) :
    bridgeRead t * Pauli.toMatrix P = F2.sign ℂ (t ⬝ᵥ (P.x ∘ Sum.inr)) •
      (Pauli.toMatrix (patchPauli P) * bridgeRead (t + P.z ∘ Sum.inr)) := by
  ext y u
  rw [mul_pauli,Matrix.smul_apply,pauli_mul]
  simp only [bridgeRead,Split.readOp_apply,bridgeWord]
  let x := u ∘ Sum.inl
  let g := u ∘ Sum.inr
  let a := P.x ∘ Sum.inl
  have dot : P.z ⬝ᵥ u = P.z ∘ Sum.inl ⬝ᵥ x + P.z ∘ Sum.inr ⬝ᵥ g := by
    simp only [dotProduct,Fintype.sum_sum_type]
    rfl
  have copy : y = x+a ↔ y+a=x := by
    constructor <;> intro h
    · rw [h,add_assoc,F2.vec_add_self,add_zero]
    · rw [← h,add_assoc,F2.vec_add_self,add_zero]
  change (if y=x+a then plusAmp ^ m * F2.sign ℂ (t ⬝ᵥ (g + P.x ∘ Sum.inr)) else 0) *
    (Complex.I ^ P.phase.val * F2.sign ℂ (P.z ⬝ᵥ u)) = _ *
    ((Complex.I ^ P.phase.val * F2.sign ℂ ((P.z ∘ Sum.inl) ⬝ᵥ (y+a))) *
    (if y+a=x then plusAmp ^ m * F2.sign ℂ ((t + P.z ∘ Sum.inr) ⬝ᵥ g) else 0))
  simp only [copy,dot]
  by_cases h : y+a=x <;> simp only [h,ite_true,ite_false,mul_zero,zero_mul]
  rw [dotProduct_add,add_dotProduct,sign_add,sign_add,sign_add]
  ring

/-- Finish the extraction with the actual noiseless bridge read and the
physical Z layer selected by its observed record t. -/
noncomputable def finished (h : Insertions m) (s : Rows m) (t : Fin m → F2) :=
  Pauli.toMatrix (frame t) * (bridgeRead t * faulty h s)

theorem finished_eq (h : Insertions m) (s : Rows m) (t : Fin m → F2) :
    let D := h.outputPauli
    let s' := s + h.flip
    let t' := t + D.z ∘ Sum.inr
    finished h s t =
      (h.readSign s * F2.sign ℂ (t ⬝ᵥ (D.x ∘ Sum.inr)) * Split.scalar s' t') •
        (Pauli.toMatrix (frame t * patchPauli D * frame t') * parityProj m (∑ r, s' r)) := by
  dsimp only
  rw [finished,faulty_eq,Matrix.mul_smul,← Matrix.mul_assoc (bridgeRead t),bridgeRead_pauli,
    Matrix.smul_mul,Matrix.mul_assoc _ (bridgeRead _),Split.raw_branch,ideal_record,bridgeWord]
  simp only [Matrix.mul_smul,smul_smul,map_mul,mul_assoc]

end LatticeSurgery.Seam.Noise
