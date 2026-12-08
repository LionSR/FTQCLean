/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamBulkInstrument
import FTQCLean.Codes.Quantum.SurfaceSeamFaults
import FTQCLean.Clifford.Matrix.Gates

/-!
# Located Pauli insertions in a serial Z-row instrument

The target is `none`, prepared in zero and measured in Z. Each occupied
data control drives one CNOT to that target. Nonparticipants are physical
waits. A read fault can act just before the bra and a classical bit can flip
after it. Data waits during read commute with the target bra.
-/

open Matrix Finset QuantumCircuit
open Toric.Extraction (bitSign sign_add pauli_mul)

namespace LatticeSurgery.Seam.Bulk

variable {Q : Type} [Fintype Q] [DecidableEq Q]

noncomputable abbrev native (q : Q) := (layer q).kraus KrausGate.ev (couplingIndex [q]).1

theorem native_cnot (q : Q) : native q = Clifford.cnot (some q) none := by
  ext y x
  have src : pack (x none) (x ∘ some) = x := funext fun w => by cases w <;> rfl
  have dst : pack (x none + x (some q)) (x ∘ some) =
      Function.update x none (x none + x (some q)) := by
    funext w
    cases w <;> simp [pack]
  have gate := couplings_apply [q] (couplingIndex [q]) y (x none) (x ∘ some)
  simp only [couplings,couplingIndex,Circuit.kraus,Matrix.one_mul,src,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Function.comp_apply,dst] at gate
  exact gate

def site {V : Type} [DecidableEq V] (v : V) (P : Pauli Unit) : Pauli V :=
  ⟨Pi.single v (P.x ()),Pi.single v (P.z ()),P.phase⟩

omit [Fintype Q] in
/-- The Bool slots denote the target (false) and the data control (true).
The label is one two-output Pauli, including its global phase. -/
def cell (q : Q) (P : Pauli Bool) : Pauli (Option Q) :=
  let word (v : Bool → F2) := pack (v false) (Pi.single q (v true))
  ⟨word P.x,word P.z,P.phase⟩

/-- All physically available sites of one row. The gate index must belong
to the measured support; a gate-layer data wait is on a different wire. -/
inductive Fault (u : Q → F2) where
  | prep (w : Option Q) (P : Pauli Unit)
  | gate (q : {q // u q = 1}) (P : Pauli Bool)
  | wait (q : {q // u q = 1}) (v : Q) (free : v ≠ q.val) (P : Pauli Unit)
  | read (w : Option Q) (P : Pauli Unit)
  | report

structure Insertions (Q : Type) where
  prepared : Pauli (Option Q)
  after : Q → Pauli (Option Q)
  atRead : Pauli (Option Q)
  report : F2

omit [Fintype Q] in
def Fault.prepared {u : Q → F2} : Fault u → Pauli (Option Q)
  | .prep w P => site w P
  | _ => 1

omit [Fintype Q] in
def Fault.after {u : Q → F2} (q : Q) : Fault u → Pauli (Option Q)
  | .gate v P => if v.val = q then cell q P else 1
  | .wait v w _ P => if v.val = q then site (some w) P else 1
  | _ => 1

omit [Fintype Q] in
def Fault.atRead {u : Q → F2} : Fault u → Pauli (Option Q)
  | .read w P => site w P
  | _ => 1

def Fault.reportBit {u : Q → F2} : Fault u → F2
  | .report => 1
  | _ => 0

def collect {u : Q → F2} (fs : List (Fault u)) : Insertions Q :=
  ⟨(fs.map Fault.prepared).reverse.prod, fun q => (fs.map (Fault.after q)).reverse.prod,
    (fs.map Fault.atRead).reverse.prod,(fs.map Fault.reportBit).sum⟩

noncomputable def run (h : Insertions Q) :
    List Q → Matrix (Option Q → F2) (Option Q → F2) ℂ
  | [] => 1
  | q::qs => run h qs * (Pauli.toMatrix (h.after q) * native q)

def evolve (h : Insertions Q) : List Q → Pauli (Option Q) → Pauli (Option Q)
  | [], E => E
  | q::qs, E => evolve h qs (h.after q * Pauli.cnotFun (some q) none E)

theorem run_pauli (h : Insertions Q) (qs : List Q) (E : Pauli (Option Q)) :
    run h qs * Pauli.toMatrix E = Pauli.toMatrix (evolve h qs E) *
      (couplings qs).kraus KrausGate.ev (couplingIndex qs) := by
  induction qs generalizing E with
  | nil => simp [run,evolve,couplings,Circuit.kraus]
  | cons q qs ih =>
    have gate : native q * Pauli.toMatrix E =
        Pauli.toMatrix (Pauli.cnotFun (some q) none E) * native q := by
      rw [native_cnot]
      exact Clifford.cnot_mul_toMatrix _ _ (by simp) E
    change (run h qs * (Pauli.toMatrix (h.after q) * native q)) * Pauli.toMatrix E =
      Pauli.toMatrix (evolve h qs _) * ((couplings qs).kraus _ _ * native q)
    rw [Matrix.mul_assoc,Matrix.mul_assoc,gate,← Matrix.mul_assoc (Pauli.toMatrix _),
      ← map_mul,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
    rfl

def dataPart (P : Pauli (Option Q)) : Pauli Q := ⟨P.x ∘ some,P.z ∘ some,P.phase⟩

theorem capped_pauli (b : F2) (P : Pauli (Option Q))
    (K : Matrix (Option Q → F2) (Option Q → F2) ℂ) :
    capped b (Pauli.toMatrix P * K) = bitSign (P.z none * (b + P.x none)) •
      (Pauli.toMatrix (dataPart P) * capped (b + P.x none) K) := by
  ext y x
  rw [capped_eq,submatrix_apply,pauli_mul,Matrix.smul_apply,pauli_mul,capped_eq,submatrix_apply]
  have shift : pack b y + P.x = pack (b + P.x none) (y + (dataPart P).x) :=
    funext fun w => by cases w <;> rfl
  have dot : P.z ⬝ᵥ (pack b y + P.x) =
      P.z none * (b + P.x none) + (dataPart P).z ⬝ᵥ (y + (dataPart P).x) := by
    rw [dotProduct,Fintype.sum_option]
    rfl
  rw [dot,shift,sign_add]
  change (Complex.I ^ P.phase.val * (_ * _)) * _ = _ * ((Complex.I ^ P.phase.val * _) * _)
  ring

noncomputable def finalFrame (u : Q → F2) (h : Insertions Q) :=
  h.atRead * evolve h (supportOrder u) h.prepared

noncomputable def faulty (u : Q → F2) (h : Insertions Q) (b : F2) :=
  capped (b + h.report)
    (Pauli.toMatrix h.atRead * (run h (supportOrder u) * Pauli.toMatrix h.prepared))

/-- The surviving Pauli carries the global phase; its removed Z-target
component supplies a branch-dependent sign. -/
theorem faulty_eq (u : Q → F2) (h : Insertions Q) (b : F2) :
    let P := finalFrame u h
    let clean := b + h.report + P.x none
    faulty u h b = bitSign (P.z none * clean) • (Pauli.toMatrix (dataPart P) * read u clean) := by
  dsimp only
  rw [faulty,run_pauli,← Matrix.mul_assoc,← map_mul,capped_pauli,capped_eq]
  rfl

end LatticeSurgery.Seam.Bulk
