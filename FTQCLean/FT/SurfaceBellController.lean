/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceBellInstruments

/-!
# An adaptive controller with no final projection

An unknown frame may survive on every live patch. The controller
uses only visible bits. Its proof records a prior location and an
orientation per patch, permitting a union bound before execution.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## All continuations after a live merge or gate

The hidden records may have different cardinalities from those of the
comparison operation. Summing the physical instrument is justified by
completeness, including when the decoded branch has zero Born mass.
-/

section Continuation

open Memory (Gate)
open Memory.Extraction (MemoryDraw)

variable {n m T : ℕ}

theorem merge_agrees (a : Frame n m) (g : Pair n) (f : Faults m T) (d : EndDraw m)
    (good : ¬ (augmented f (enter g a) d.arrive).Fails)
    {C D : Follow n m} (hd : Homogeneous D) (next : Agrees (leave g a d) C D)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ r, C (parity r) (surgery g f d r *ᵥ (a.op *ᵥ ψ)) =
      ∑ b, D b (g.ideal m b *ᵥ ψ) := by
  have h := surgery_resolves g f d a good
  refine Eq.trans ?_ (h.continuation D hd enc)
  refine sum_congr rfl fun r _ => ?_
  rw [reframe a (leave g a d) (surgery g f d)]
  exact next _ _ (stays h enc r)

theorem gate_agrees (a : Frame n m) (g : Gate) {i j : Fin n} (h : i ≠ j)
    (f : MemoryDraw m T) (d : EndDraw m)
    (good : ¬ (account f (afterPair g i j a) d.arrive).Fails)
    {C D : Follow n m} (hd : Homogeneous D) (next : Agrees (a.place i j d.release) C D)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ r, C 0 (gate g i j f d r *ᵥ (a.op *ᵥ ψ)) =
      ∑ _ : Unit, D 0 (g.ideal i m *ᵥ ψ) := by
  have truth := gate_resolves g h f d a good
  have eq := truth.continuation (fun _ => D 0) (fun _ => hd 0) (g.maps i enc)
  simp only [Matrix.one_mulVec] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (next 0 _ (stays truth (g.maps i enc) r))
  rw [reframe a (a.place i j d.release) (gate g i j f d), compareGate,
    Matrix.mulVec_mulVec ψ _ (g.ideal i m), Matrix.mul_assoc, g.isometry, Matrix.mul_one]

end Continuation

/-!
## Fixed candidates for inherited residuals

The proof enumerates the reserved row that released the patch, its
side, and the current orientation. These indices exist before the
fault draw. They are not selected using the measurement transcript
when bounding any one event.
-/

section Origins

variable {R : Type} {m n : ℕ}

abbrev Origin (R : Type) := Option (R × Bool × Bool)

def residualAt (D : R → EndDraw m) : Origin R → Single m
  | none => 0
  | some (i, right, b) => rotate b (side (D i).release right)

def Allowed (D : R → EndDraw m) (v : Single m) : Prop := ∃ x, residualAt D x = v

def Live (D : R → EndDraw m) (a : Frame n m) : Prop := ∀ i, Allowed D (a i)

variable {D : R → EndDraw m} {a : Frame n m}

theorem allowed_zero (D : R → EndDraw m) : Allowed D 0 := ⟨none, rfl⟩

theorem allowed_rotate {v : Single m} (h : Allowed D v) (b : Bool) :
    Allowed D (rotate b v) := by
  obtain ⟨_|⟨i, right, c⟩, rfl⟩ := h
  · refine ⟨none, ?_⟩
    cases b <;> rfl
  · refine ⟨some (i, right, xor b c), ?_⟩
    cases b <;> cases c
    · rfl
    · rfl
    · rfl
    · exact (turn_twice SurfaceDual.trq_involutive _).symm

theorem Live.zero (D : R → EndDraw m) : Live D (0 : Frame n m) :=
  fun _ => allowed_zero D

theorem Live.clear (h : Live D a) (i : Fin n) : Live D (a.set i 0) := by
  intro k
  by_cases hk : k = i
  · simpa [Frame.set, hk] using allowed_zero D
  · simpa [Frame.set, hk] using h k

theorem Live.release (h : Live D a) (i j : Fin n) (b : Bool) (r : R) :
    Live D (a.place i j (rotateBoth b (D r).release)) := by
  intro k
  unfold Frame.place
  split_ifs
  · rw [rotate_side]
    exact ⟨some (r, false, b), rfl⟩
  · rw [rotate_side]
    exact ⟨some (r, true, b), rfl⟩
  · exact h k

end Origins

/-!
## One live adaptive instruction

The decoder never sees the input frame or the source of a residual.
The actual instrument depends only on the reserved device, the terminal
faults, the target requested by the controller and the supplied patch.
-/

section Instruction

open LatticeSurgery.Seam.Parallel.Register Register.Factory
open Memory.Extraction (DeviceDraw)
open Memory.Extraction.DeviceDraw (device)

variable {m n : ℕ} {R : Type}

noncomputable def readMask (s : DeviceDraw m) := F2.indicator (device s).flips

noncomputable def adjusted (s : DeviceDraw m) (d : EndDraw m) (u v : Single m) : Device m where
  merge := augmented (device s).merge (packMask u v) d.arrive
  memory := account (Memory.Extraction.DeviceDraw.memory s) (packMask u v) d.arrive
  flips := F2.support (observed (readMask s) u)

def Safe (D : R → EndDraw m) (s : DeviceDraw m) (d : EndDraw m) : Prop :=
  ∀ x y, ¬ (adjusted s d (residualAt D x) (residualAt D y)).Bad

def Delivered (p : Patch m) : Prop :=
  ∀ dst, ∃ c : ℂ, Target.supply p.ket dst = c • Target.ket m dst

noncomputable def actual (s : DeviceDraw m) (d : EndDraw m) (p : Patch m) :
    Act n → Register.Instrument n m
  | .merge g => ⟨MergeTape m m, surgery g (device s).merge d, parity, surgery_tp g _ d⟩
  | .gate g i j h => ⟨MemTape m m, gate g i j (Memory.Extraction.DeviceDraw.memory s) d,
      fun _ => 0, gate_tp g h _ d⟩
  | .read i dst => ⟨PatchWord m, Readout.actual i (Target.supply p.ket dst) (readMask s),
      Readout.decoded, Readout.tp_actual i (Target.supply_mass p.ket dst) _⟩

variable {D : R → EndDraw m} {s : DeviceDraw m} {d : EndDraw m} {a : Frame n m}

theorem Safe.pair (h : Safe D s d) {u v : Single m}
    (hu : Allowed D u) (hv : Allowed D v) : ¬ (adjusted s d u v).Bad := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  exact h x y

theorem Safe.read (h : Safe D s d) (ha : Live D a) (i : Fin n) :
    ¬ Readout.Fails (observed (readMask s) (a i)) := by
  have e := h.pair (ha i) (allowed_zero D)
  simpa only [adjusted, F2.indicator_support] using (not_or.mp (not_or.mp e).2).2

theorem Safe.merge (h : Safe D s d) (ha : Live D a) (g : Pair n) :
    ¬ (augmented (device s).merge (enter g a) d.arrive).Fails := by
  rw [enter, Frame.pair, rotate_packed]
  exact (not_or.mp (h.pair (allowed_rotate (ha g.i) g.rough)
    (allowed_rotate (ha g.j) g.rough))).1

theorem Safe.gate (h : Safe D s d) (ha : Live D a) (g : Memory.Gate) {i j : Fin n} (ne : i ≠ j) :
    ¬ (account (Memory.Extraction.DeviceDraw.memory s) (afterPair g i j a) d.arrive).Fails := by
  simp only [afterPair, Frame.pair, afterGate, Frame.set, Function.update_self,
    Function.update_of_ne (Ne.symm ne)]
  exact (not_or.mp (not_or.mp (h.pair (allowed_rotate (ha i) (had g)) (ha j))).2).1

end Instruction

/-!
## Adaptive agreement with a live physical register

A single set of safe reservations works for every continuation, including
branches in which measurement results select different later operations.
The final comparison uses Born mass on the live state. It never projects
the surviving register back into the code.
-/

section Controller

open LatticeSurgery.Seam.Parallel.Register Register.Factory
open Memory.Extraction (DeviceDraw)

variable {m n k s : ℕ} {R Y : Type} {D : R → EndDraw m} {a : Frame n m}

theorem action_agrees (r : R) {u : DeviceDraw m} (safe : Safe D u (D r)) {p : Patch m}
    (supply : Delivered p) (act : Act n) (ha : Live D a) {C V : Follow n m}
    (hc : Homogeneous C) (hv : Homogeneous V) (next : ∀ b, Live D b → Agrees b C V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (actual u (D r) p act).eval C (a.op *ᵥ ψ) = (act.ideal m).eval V ψ := by
  cases act with
  | merge g =>
    exact merge_agrees a g _ _ (safe.merge ha g) hv
      (next _ (ha.release g.i g.j g.rough r)) enc
  | gate g i j h =>
    exact gate_agrees a g h _ _ (safe.gate ha g h) hv (next _ (ha.release i j false r)) enc
  | read i dst =>
    exact read_agrees a i dst (Target.supply_mass _ _) (supply dst) _
      (safe.read ha i) hc hv (next _ (ha.clear i)) enc

variable [DecidableEq Y]

theorem controller (P : Controller n s Y k) (row : Fin k → Fin s → R)
    (u : Fin k → Fin s → DeviceDraw m) (p : Fin k → Fin s → Patch m)
    (safe : ∀ i j, Safe D (u i j) (D (row i j))) (ok : ∀ i j, Delivered (p i j))
    (ha : Live D a) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (y : Y) :
    P.eval (fun i j => actual (u i j) (D (row i j)) (p i j)) (a.op *ᵥ ψ) y =
      P.ideal ψ y := by
  induction P generalizing ψ a with
  | output z => simp [Controller.eval, Controller.ideal, Frame.mass_op]
  | step c act next ih =>
    rw [Controller.ideal, Controller.eval, Controller.eval]
    refine action_agrees (row 0 c) (safe 0 c) (ok 0 c) act ha ?_ ?_ ?_ enc
    · exact fun b e φ => (next b).eval_smul _ e φ y
    · exact fun b e φ => (next b).ideal_smul e φ y
    · intro b hb z φ hφ
      exact ih z (fun i => row i.succ) (fun i => u i.succ) (fun i => p i.succ)
        (fun i => safe i.succ) (fun i => ok i.succ) hb hφ

end Controller

end LatticeSurgery.Seam.Parallel.Bell
