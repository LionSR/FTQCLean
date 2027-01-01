/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Addresses

/-!
# Interpreting an arbitrary physical draw on the static addresses

An instruction is identified by one distinguished address. A label
can depend on the entire fault seed. Its allowed support is always
the original preassigned region intersected with the physical path.
Disabling labels on a marked location is allowed. Enabling both
Pauli components at a data address costs that one location.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Layout

open SurfaceGrowth

variable {X Ω Loc : Type} {m B K k s r : ℕ}

/-- Fault values before restricting them to their actual supports.
The seed includes any randomness used for choosing these labels. -/
structure Marks (Ω Loc : Type) (m B : ℕ) where
  merge : Ω → Loc → Faults m m
  x : Ω → Loc → Bool
  z : Ω → Loc → Bool
  read : Ω → Loc → Bool
  /-- The reserved encoder addresses are available before selecting its fault values. -/
  damaged : Ω → (Fin (B + 1) ↪ Loc) → PatchWord 1 → ℂ

open scoped Classical in
noncomputable def clip (f : Faults m m) (S : Finset (Operation m m)) : Faults m m where
  scan i := (f.scan i).filter fun a => decide (Sum.inl (i, a.1) ∈ S)
  extra u := if Sum.inr u ∈ S then f.extra u else 0
  terminal q := if Sum.inr (Faults.terminalSlot q) ∈ S then f.terminal q else 0

theorem clip_on (f : Faults m m) (S : Finset (Operation m m)) : (clip f S).On S := by
  classical
  refine ⟨fun i a ha => of_decide_eq_true (List.mem_filter.mp ha).2, ?_, ?_⟩
  · intro u h
    exact Classical.byContradiction fun hn => h (ite_eq_right hn)
  · intro q h
    exact Classical.byContradiction fun hn => h (ite_eq_right hn)

def anchor (e : Instruction m ↪ Loc) : Loc := e (.inr (.inr (.inl (0, 0))))

variable [DecidableEq Loc]

noncomputable def active [Fintype X] (S : Finset Loc) (e : X ↪ Loc) (mark : Loc → Bool) :=
  univ.filter fun a => e a ∈ S ∧ mark (e a)

theorem active_subset [Fintype X] (S : Finset Loc) (e : X ↪ Loc) (mark : Loc → Bool) :
    (active S e mark).map e ⊆ S := by
  intro l hl
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hl
  exact (mem_filter.mp hu).2.1

def memoryX : MemSlot m m ↪ Instruction m :=
  frameX.trans ((left _ _).trans (right _ _))

def memoryZ : MemZSlot m m ↪ Instruction m :=
  frameZ.trans ((left _ _).trans (right _ _))

def readSlot : SurfaceQubit m ↪ Instruction m :=
  (right _ _).trans (right _ _)

variable (path : Ω → Finset Loc)

noncomputable def port (L : Marks Ω Loc m B) (e : Instruction m ↪ Loc) : Port path m where
  scan := (left _ _).trans e
  loc ω := active (path ω) ((left _ _).trans e) fun _ => true
  fits _ := active_subset _ _ _
  merge ω := clip (L.merge ω (anchor e)) (active (path ω) ((left _ _).trans e) fun _ => true)
  onPath _ := clip_on _ _
  x := memoryX.trans e
  z := memoryZ.trans e
  mem ω := ⟨active (path ω) (memoryX.trans e) (L.x ω),
    active (path ω) (memoryZ.trans e) (L.z ω)⟩
  fitsX _ := active_subset _ _ _
  fitsZ _ := active_subset _ _ _
  read := readSlot.trans e
  flips ω := active (path ω) (readSlot.trans e) (L.read ω)
  fitsRead _ := active_subset _ _ _

theorem port_within (L : Marks Ω Loc m B) (e : Instruction m ↪ Loc) :
    Within e (port path L e).region :=
  (Within.part (left _ _) e).union (((Within.part memoryX e).union
    (Within.part memoryZ e)).union (Within.part readSlot e))

def stageEmb (i : Fin K) (e : SourceAddr B K ↪ Loc) : SurfaceDelivery.StageEmb Loc i.val where
  eX₁ := (frameX.trans (left _ _)).trans ((stageAddr B K i).trans e)
  eZ₁ := (frameZ.trans (left _ _)).trans ((stageAddr B K i).trans e)
  eX₂ := (frameX.trans (right _ _)).trans ((stageAddr B K i).trans e)
  eZ₂ := (frameZ.trans (right _ _)).trans ((stageAddr B K i).trans e)

theorem stage_within (i : Fin K) (e : SourceAddr B K ↪ Loc) :
    Within e (stageEmb i e).region := by
  let f := (stageAddr B K i).trans e
  refine Within.trans (f := stageAddr B K i) ?_
  exact ((Within.part (frameX.trans (left _ _)) f).union
    (Within.part (frameZ.trans (left _ _)) f)).union
      ((Within.part (frameX.trans (right _ _)) f).union (Within.part (frameZ.trans (right _ _)) f))

noncomputable def source (L : Marks Ω Loc m B) (e : SourceAddr B K ↪ Loc) :
    Source path (B + 1 : ℕ) K where
  encoder := univ.map ((left _ _).trans e)
  size := by simp
  damaged ω := L.damaged ω ((left (Fin (B + 1)) _).trans e)
  emb i := stageEmb i e
  lines ω i :=
    let g := stageEmb i e
    ⟨active (path ω) g.eX₁ (L.x ω), active (path ω) g.eZ₁ (L.z ω),
      active (path ω) g.eX₂ (L.x ω), active (path ω) g.eZ₂ (L.z ω)⟩
  fits _ _ := ⟨active_subset _ _ _, active_subset _ _ _, active_subset _ _ _, active_subset _ _ _⟩

theorem source_within (L : Marks Ω Loc m B) (e : SourceAddr B K ↪ Loc) :
    Within e (source path L e).region :=
  (Within.part (left _ _) e).union (Within.all fun i => stage_within i e)

end Layout

end LatticeSurgery.Seam.Parallel.Register.Factory
