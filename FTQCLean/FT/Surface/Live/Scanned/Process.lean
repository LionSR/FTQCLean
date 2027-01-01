/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Phase

/-!
# Comparing adaptive processes one fine record at a time

The bijection retains every visible branch and the complete
unnormalized operator up to phase. A continuation is selected
by its recorded bit and can use that bit arbitrarily.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y]

def SameProcess (P Q : Process X Y A) : Prop :=
  ∃ e : P.Tape ≃ Q.Tape, ∀ t, P.value t = Q.value (e t) ∧ Phase (P.op t) (Q.op (e t))

namespace SameProcess

variable {P Q : Process X Y A} {L M : A → Process Y Z B}

omit [DecidableEq Y] in
theorem refl (P : Process X Y A) : SameProcess P P :=
  ⟨.refl _, fun _ => ⟨rfl, Phase.refl _⟩⟩

theorem bind (h : SameProcess P Q) (k : ∀ a, SameProcess (L a) (M a)) :
    SameProcess (P.bind L) (Q.bind M) := by
  obtain ⟨e, he⟩ := h
  have step (t : P.Tape) : SameProcess (L (P.value t)) (M (Q.value (e t))) := by
    rw [(he t).1]
    exact k _
  unfold SameProcess at step
  choose f hf using step
  refine ⟨Equiv.sigmaCongr e f, ?_⟩
  rintro ⟨t, u⟩
  exact ⟨(hf t u).1, (hf t u).2.mul (he t).2⟩

theorem seq {U V : Process Y Z B} (h : SameProcess P Q) (k : SameProcess U V) :
    SameProcess (P.thenDo U) (Q.thenDo V) :=
  h.bind (L := fun _ => U) (M := fun _ => V) (fun _ => k)

omit [DecidableEq Y] in
theorem records (h : SameProcess P Q) {v w : X → ℂ} (g : Phase v w) :
    ∃ e : P.Tape ≃ Q.Tape, ∀ t,
      P.value t = Q.value (e t) ∧ Phase (P.run v t) (Q.run w (e t)) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun t => ⟨(he t).1, (he t).2.apply g⟩⟩

end SameProcess

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
