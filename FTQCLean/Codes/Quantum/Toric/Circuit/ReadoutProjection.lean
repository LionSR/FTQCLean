/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.Distance
import FTQCLean.Codes.Quantum.Toric.Circuit.DestructiveInstrument

/-!
# Single-sector histories for destructive toric readout

The CSS extraction circuit transports each binary Pauli component separately.
Projecting all labels retains the corresponding repeated check records at
the original charged locations and removes the opposite data syndrome.
-/

open Finset Matrix

namespace Toric.Extraction

variable {L : ℕ}

def Sector.measuredCheck (s : Sector) (u : Site L) : Anc L :=
  match s with | .x => .inr u | .z => .inl u

def Sector.checkBoundary (s : Sector) : (Edge L → F2) →+ (Site L → F2) :=
  match s with
  | .x => { toFun := plaquetteBoundary
            map_zero' := by funext u; exact congrFun (boundary.map_zero) u.swap
            map_add' := fun p q => funext fun u =>
              congrFun (boundary.map_add (dualChain p) (dualChain q)) u.swap }
  | .z => boundary.toAddMonoidHom

/-- The two logical bits inferred from a data word, in the order of the
chosen primal or dual cut representatives. -/
def Sector.logicalLabel (s : Sector) (cut : Site L) : (Edge L → F2) →+ F2 × F2 :=
  match s with
  | .x => { toFun := dualWinding cut
            map_zero' := (winding cut.swap).map_zero
            map_add' := fun _ _ => (winding cut.swap).map_add _ _ }
  | .z => (winding cut).toAddMonoidHom

@[simp] theorem component_project {ι : Type} (s : Sector) (P : Pauli ι) :
    s.component (s.projectPauli P) = s.component P := by cases s <;> rfl

private theorem project_mul {ι : Type} [Fintype ι] (s : Sector) (P Q : Pauli ι) :
    s.projectPauli (P*Q) = s.projectPauli P * s.projectPauli Q := by
  cases s <;> simp [Sector.projectPauli, GenPauli.ofX_add, GenPauli.ofZ_add]

private theorem project_act_zero (s : Sector) (d : Direction) : act s d (0 : Bits L) = 0 := by
  funext w
  cases w <;> simp [act]

private theorem project_propagate (s : Sector) (d : Direction) (P : Pauli (Wire L)) :
    propagate d (s.projectPauli P) = s.projectPauli (propagate d P) := by
  cases s <;> apply GenPauli.ext_iff.mpr <;> simp [propagate, Sector.projectPauli, project_act_zero]

private theorem projected_frame (s : Sector) (h : Insertions L) (ds : List Direction)
    (P : Pauli (Wire L)) :
    frameAfter (h.project s) ds (s.projectPauli P) = s.projectPauli (frameAfter h ds P) := by
  induction ds generalizing P with
  | nil => rfl
  | cons d ds ih =>
    change frameAfter _ ds (s.projectPauli (h.afterCnot d) * propagate d (s.projectPauli P)) = _
    rw [project_propagate, ← project_mul, ih]
    rfl

@[simp] theorem output_project (s : Sector) (h : Insertions L) :
    (h.project s).output = s.projectPauli h.output := by
  have hf : (h.project s).finalFrame = s.projectPauli h.finalFrame :=
    projected_frame s h schedule _
  rw [Insertions.output, hf, Insertions.output, project_mul]
  cases s <;> rfl

private theorem keepRead_add (s : Sector) (a : Anc L) (p q : F2) :
    s.keepRead a (p+q) = s.keepRead a p + s.keepRead a q := by
  cases s <;> cases a <;> simp [Sector.keepRead]

theorem flip_project (s : Sector) (h : Insertions L) (a : Anc L) :
    (h.project s).flip a = s.keepRead a (h.flip a) := by
  have hf : (h.project s).finalFrame = s.projectPauli h.finalFrame :=
    projected_frame s h schedule _
  rw [Insertions.flip, Insertions.flip, Pi.add_apply, Pi.add_apply, hf, keepRead_add]
  cases s <;> cases a <;> rfl

private theorem project_combine (s : Sector) (h k : Insertions L) :
    (h.combine k).project s = (h.project s).combine (k.project s) := by
  simp [Insertions.combine, Insertions.project, project_mul, keepRead_add, Pi.add_def]

private theorem install_project (s : Sector) (fs : List (Fault L)) :
    install (fs.map (Fault.project s)) = (install fs).project s := by
  induction fs with
  | nil =>
    change quiet L = (quiet L).project s
    simp only [quiet, Insertions.project, projectPauli_one, Insertions.mk.injEq, true_and,
      and_true]
    funext a
    cases s <;> cases a <;> rfl
  | cons f fs ih =>
    change (f.project s).insert.combine (install (fs.map (Fault.project s))) = _
    rw [f.insert_project, ih, ← project_combine]
    rfl

def projectRounds (s : Sector) (hs : List (List (Fault L))) :=
  hs.map (List.map (Fault.project s))

theorem evolved_project (s : Sector) (hs : List (List (Fault L))) (E : Pauli (Edge L)) :
    evolved (projectRounds s hs) (s.projectPauli E) = s.projectPauli (evolved hs E) := by
  induction hs generalizing E with
  | nil => rfl
  | cons fs hs ih =>
    change evolved (projectRounds s hs) ((install (fs.map _)).output * _) = _
    rw [install_project, output_project, ← project_mul, ih]
    rfl

private theorem syndrome_project (hL : 2 ≤ L) (s : Sector) (E : Pauli (Edge L)) (a : Anc L) :
    Pauli.syndrome (checks hL) (s.projectPauli E) a =
      s.keepRead a (Pauli.syndrome (checks hL) E a) := by
  simp only [syndrome_checks]
  cases s <;> cases a <;> simp [Sector.projectPauli, Sector.keepRead, plaquetteBoundary, dualChain]

/-- X-only histories keep every physical face record and set every star record
to zero. Z-only histories satisfy the exchanged statement. -/
theorem extractionRecords_project (hL : 2 ≤ L) (s : Sector) (hs : List (List (Fault L)))
    (E : Pauli (Edge L)) :
    extractionRecords hL (projectRounds s hs) (s.projectPauli E) =
      (extractionRecords hL hs E).map (fun r a => s.keepRead a (r a)) := by
  induction hs generalizing E with
  | nil => rfl
  | cons fs hs ih =>
    simp only [projectRounds, List.map_cons, extractionRecords, install_project, output_project,
      ← project_mul, List.cons.injEq]
    refine ⟨funext fun a => ?_, ih _⟩
    simp only [Pi.add_apply, syndrome_project, flip_project, keepRead_add]

theorem admissible_project (s : Sector) (hs : List (List (Fault L))) (ha : Admissible hs) :
    Admissible (projectRounds s hs) := by
  induction hs with
  | nil => trivial
  | cons fs hs ih =>
    obtain ⟨hn,ht,ha⟩ := ha
    have slots : (fs.map (Fault.project s)).map Fault.slot = fs.map Fault.slot := by
      simp [List.map_map, Function.comp_def]
    refine ⟨slots ▸ hn, ?_, ih ha⟩
    intro hne e
    rw [slots]
    exact ht (fun h => hne (by simp [h])) e

@[simp] theorem cost_project (s : Sector) (hs : List (List (Fault L))) :
    cost (projectRounds s hs) = cost hs := by
  simp [cost, projectRounds, List.length_flatten, List.map_map, Function.comp_def]

theorem projection_idempotent (s : Sector) (hs : List (List (Fault L))) :
    projectRounds s (projectRounds s hs) = projectRounds s hs := by
  have hk (a : Anc L) (b : F2) : s.keepRead a (s.keepRead a b) = s.keepRead a b := by
    cases s <;> cases a <;> rfl
  have hp {ι : Type} (P : Pauli ι) : s.projectPauli (s.projectPauli P) = s.projectPauli P := by
    cases s <;> rfl
  have hf (f : Fault L) : (f.project s).project s = f.project s := by
    cases f <;> simp [Fault.project, hk, hp]
  simp [projectRounds, List.map_map, Function.comp_def, hf]

end Toric.Extraction
