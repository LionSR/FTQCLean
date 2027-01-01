/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Support
import FTQCLean.FT.Surface.Initialization.Identified

/-!
# A single physical fault on the work preparation

The location is the feedback pulse at the first corner. It belongs
to the preparation subcircuit of a particular register port. On every
positive-weight sample the resulting work patch has no support on
the Z code, before the first register action.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Square)
open Bell

namespace Route

variable {K : ℕ} {A B : Type} [Fintype A] [Fintype B]

def strike {j : Job K A B} (e : (Job.circuit j).Event) : Space K A B := .inr ⟨j, e⟩

omit [Fintype A] [Fintype B] in
theorem injective (j : Job K A B) : Function.Injective (strike (j := j)) := by
  intro e f h
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2

theorem at_source (j : Job K A B) (e : (Job.circuit j).Event) :
    Lots.sub Job.circuit (fresh (LastPulse.path (strike e))) j true = {e} := by
  ext x
  simp only [Lots.sub, fresh, Relay.Ledger.mem_restrict, LastPulse.path, ↓reduceIte, mem_singleton]
  exact (injective j).eq_iff

def workJob (a : A) : Job K A B := Job.extra a (.inr (.inr false))

noncomputable def fault (a : A) (q : SurfaceQubit (K + 1)) : Space K A B :=
  strike (j := workJob a) ((square (K + 1)).last q)

def marks : Bool → Space K A B → Stamp := fun _ _ => Memory.Extraction.xStamp

theorem single (a : A) (q : SurfaceQubit (K + 1)) :
    residual (LastPulse.path (fault a q)) (marks (B := B)) true (workJob a) =
      (square (K + 1)).residual false ((square (K + 1)).fired q) := by
  let C := square (K + 1)
  let f := fresh (LastPulse.path (fault (B := B) a q))
  let j : Job K A B := workJob a
  have h : Lots.sub Job.circuit f j true = {C.last q} :=
    at_source j (C.last q)
  change C.residual false (C.draw (Lots.sub Job.circuit f j)
    (fun _ _ => Memory.Extraction.xStamp) true) = C.residual false (C.fired q)
  unfold Initialization.Patch.fired Initialization.Patch.draw Memory.Extraction.Plan.draw
    Memory.Extraction.Reservation.path
  erw [h]
  rfl

variable {v : Inputs K A B}

theorem work_hit (a : A) (q : SurfaceQubit (K + 1))
    (h : Lands (LastPulse.path (fault a q)) marks true v) :
    Scanned.Phase (v (workJob a)).ket
      (pa (Pi.single q 1, 0) *ᵥ Target.ket (K + 1) .zero) := by
  have e := square_at h a (.inr (.inr (.inr false)))
  change Scanned.Phase (v (workJob a)).ket
    (pa (residual (LastPulse.path (fault a q)) (marks (B := B)) true (workJob a)) *ᵥ
      Target.ket (K + 1) .zero) at e
  rw [single] at e
  exact chain e (last_square _ _)

def corner (K : ℕ) : SurfaceQubit (K + 1) := .inl (0, 0)

theorem off (a : A) (h : Lands (LastPulse.path (fault a (corner K))) marks true v) :
    (v (workJob a)).ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace := by
  obtain ⟨c, _, e⟩ := work_hit a (corner K) h
  have z := Relay.Corner.displaced (Pi.single (corner K) 1, 0)
    (LastPulse.corner_seen K) (Target.mem (K + 1) .zero)
  intro enc
  apply z.outside
  · intro hz
    have hu := (Register.mass_isometry (Bell.pa_iso (Pi.single (corner K) 1, 0)) _).trans
      (Target.norm (K + 1) .zero)
    exact zero_ne_one (((mass_eq_zero_iff _).mpr hz).symm.trans hu)
  erw [e]
  exact Submodule.smul_mem _ c enc

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
