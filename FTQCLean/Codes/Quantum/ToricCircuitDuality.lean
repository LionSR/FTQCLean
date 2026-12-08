/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDetectorStencil

/-!
# Schedule-preserving duality for toric circuit detectors

In HGP coordinates, the dual of face `(i,j)` is star `(i,j)`, while the
dual of star `(i,j)` is face `(i+1,j-1)`. This half-cell translation sends
each of the four CNOT matchings to itself with control and target roles
exchanged. Time, including the terminal detector, is unchanged.
-/

namespace Toric.Extraction.CircuitDual

variable {L T : ℕ}

/-- Relabel the two species of checks and the two orientations of labelled data. -/
structure Relabelling (L : ℕ) where
  anc : Equiv.Perm (Anc L)
  edge : Equiv.Perm (Edge L)

def physical (L : ℕ) : Relabelling L where
  anc := (Equiv.sumCongr (Equiv.prodCongr (finRotate L) (finRotate L).symm)
    (Equiv.refl _)).trans (Equiv.sumComm _ _)
  edge := (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (finRotate L).symm)
    (Equiv.prodCongr (finRotate L) (Equiv.refl _))).trans (Equiv.sumComm _ _)

def Relabelling.wire (r : Relabelling L) := Equiv.sumCongr r.anc r.edge

theorem partner_commutes (d : Direction) (a : Anc L) :
    (physical L).edge (partner d a) = partner d ((physical L).anc a) := by
  rcases a with ⟨i,j⟩ | ⟨i,j⟩ <;> cases d <;> first
    | rfl
    | apply congrArg Sum.inl
    | apply congrArg Sum.inr
  all_goals apply Prod.ext
  all_goals first
    | rfl
    | exact (finRotate L).symm_apply_apply _
    | exact (finRotate L).apply_symm_apply _
    | exact ((finRotate L).symm_apply_apply _).symm
    | exact ((finRotate L).apply_symm_apply _).symm

private theorem spreads_dual (a : Anc L) :
    Sector.z.spreads ((physical L).anc a) = Sector.x.spreads a := by cases a <;> rfl

/-- Pull a dual Z frame back to the physical wires. -/
def pull (u : Bits L) : Bits L := u ∘ (physical L).wire

theorem pull_act (d : Direction) (u : Bits L) :
    pull (act .z d u) = act .x d (pull u) := by
  funext w
  rcases w with a | e
  · simp [pull, Relabelling.wire, act, spreads_dual, partner_commutes]
  · obtain ⟨a,rfl⟩ := (partner d).surjective e
    simp [pull, Relabelling.wire, act, partner_commutes, spreads_dual]

private theorem fold_act (ds : List Direction) (u : Bits L) :
    pull (ds.foldl (fun a d => act .z d a) u) =
      ds.foldl (fun a d => act .x d a) (pull u) := by
  induction ds generalizing u with
  | nil => rfl
  | cons d ds ih => simp [ih, pull_act]

private theorem pull_single (w : Wire L) (b : F2) :
    pull (Pi.single ((physical L).wire w) b) = Pi.single w b := by
  funext v
  simp [pull, Pi.single_apply]

/-- Exchange the two binary Pauli labels. The central phase is carried
unchanged; only phase-insensitive detector and data statements use this map. -/
def exchange {ι : Type} (P : Pauli ι) : Pauli ι := ⟨P.z,P.x,P.phase⟩

def Relabelling.fault (r : Relabelling L) : Fault L → Fault L
  | .prep w P => .prep (r.wire w) (exchange P)
  | .cnot d a P => .cnot d (r.anc a) (exchange P)
  | .read a b => .read (r.anc a) b
  | .readIdle e P => .readIdle (r.edge e) (exchange P)
  | .finalIdle e P => .finalIdle (r.edge e) (exchange P)

theorem pull_frame (f : Fault L) :
    pull ((physical L).fault f).insert.finalFrame.z = f.insert.finalFrame.x := by
  cases f with
  | prep w P =>
    change pull (Sector.z.component (Fault.prep _ _).insert.finalFrame) =
      Sector.x.component (Fault.prep _ _).insert.finalFrame
    rw [prep_frame_component, prep_frame_component, fold_act, pull_single]
    rfl
  | cnot d a P =>
    change pull (Sector.z.component (Fault.cnot _ _ _).insert.finalFrame) =
      Sector.x.component (Fault.cnot _ _ _).insert.finalFrame
    rw [cnot_frame_component, cnot_frame_component, fold_act, ← partner_commutes]
    have add (u v : Bits L) : pull (u+v) = pull u + pull v := rfl
    rw [add]
    congr 1
    exact congrArg₂ (· + ·) (pull_single (.inl a) _) (pull_single (.inr (partner d a)) _)
  | read a b | readIdle a b | finalIdle a b =>
    change pull (quiet L).finalFrame.z = (quiet L).finalFrame.x
    rw [quiet_frame]
    rfl

theorem output_dual (f : Fault L) (e : Edge L) :
    ((physical L).fault f).insert.output.z ((physical L).edge e) = f.insert.output.x e := by
  have frame := congrFun (pull_frame f) (.inr e)
  have idle : ((physical L).fault f).insert.outputIdle.z ((physical L).edge e) =
      f.insert.outputIdle.x e := by
    cases f with
    | readIdle q P | finalIdle q P =>
      change (Pi.single ((physical L).edge q) (P.x ()) : Edge L → F2) ((physical L).edge e) =
        (Pi.single q (P.x ()) : Edge L → F2) e
      simp [Pi.single_apply]
    | _ => rfl
  exact congrArg₂ (· + ·) idle frame

private theorem flip_dual (f : Fault L) (p : Site L) :
    ((physical L).fault f).insert.flip (.inl p) = f.insert.flip (.inr p) := by
  have frame := congrFun (pull_frame f) (.inl (.inr p))
  have read : ((physical L).fault f).insert.readError (.inl p) = f.insert.readError (.inr p) := by
    cases f with
    | read a b =>
      change (Pi.single ((physical L).anc a) b : Anc L → F2) ((physical L).anc (.inr p)) =
        (Pi.single a b : Anc L → F2) (.inr p)
      simp [Pi.single_apply]
    | _ => rfl
  exact congrArg₂ (· + ·) read frame

theorem boundary_dual (u v : Edge L → F2) (h : ∀ e, u ((physical L).edge e) = v e) :
    boundary u = plaquetteBoundary v := by
  funext ⟨i,j⟩
  rw [plaquetteBoundary_apply, ← h, ← h, ← h, ← h]
  change _ = u (.inr (i,(finRotate L).symm j)) + u (.inr (i,(finRotate L).symm (finRotate L j))) +
    (u (.inl (finRotate L i,j)) + u (.inl (finRotate L ((finRotate L).symm i),j)))
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  change u (.inl (i,j)) + u (.inl (finRotate L i,j)) +
    (u (.inr (i,j)) + u (.inr (i,(finRotate L).symm j))) = _
  abel

/-- Equality of actual detector columns at a physical face and its dual star. -/
theorem column_dual (hL : 2 ≤ L) (t k : ℕ) (f : Fault L) (p : Site L) :
    detectorColumn hL t ((physical L).fault f) k (.inl p) = detectorColumn hL t f k (.inr p) := by
  have b := congrFun (boundary_dual _ _ (output_dual f)) p
  simp [detectorColumn, Insertions.nextDetector, syndrome_checks, flip_dual, b]

/-- The executable star stencil on the dual fault computes the physical X
detector endpoints, including both outputs of a CNOT and the terminal idle. -/
theorem faultEndpoints_spec (hL : 2 ≤ L) (t : Fin T) (f : Fault L) :
    let X : DetectorCover.Detector L T → F2 := fun v => detectorColumn hL t f v.1 (.inr v.2)
    match DetectorCover.faultEndpoints t ((physical L).fault f) with
    | none => X = 0
    | some (u,v) => u ≠ v ∧ X = Pi.single u 1 + Pi.single v 1 := by
  have eq : DetectorCover.zSignature hL t ((physical L).fault f) =
      fun v => detectorColumn hL t f v.1 (.inr v.2) := funext fun v => column_dual hL t v.1 f v.2
  have h := DetectorCover.faultEndpoints_spec hL t ((physical L).fault f)
  cases he : DetectorCover.faultEndpoints t ((physical L).fault f) with
  | none => simpa only [he, eq] using h
  | some p => rcases p with ⟨u,v⟩; simpa only [he, eq] using h

end Toric.Extraction.CircuitDual
