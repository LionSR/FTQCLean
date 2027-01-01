/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Process

/-!
# Weight-preserving correspondence of the entire private tape

Matching every record includes rejected records and zero-mass
records. All products below are over private preparation tapes at
one fixed physical draw. No independence of physical faults is used.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
variable {A B I : Type}

def Coupled (R : A → A → Prop) (P Q : Draw A) : Prop :=
  ∃ e : P.Tape ≃ Q.Tape, ∀ t, P.weight t = Q.weight (e t) ∧ R (P.value t) (Q.value (e t))

namespace Coupled

variable {P Q : Draw A} {R : A → A → Prop} {S : B → B → Prop}

theorem refl (P : Draw A) (h : ∀ x, R x x) : Coupled R P P :=
  ⟨.refl _, fun _ => ⟨rfl, h _⟩⟩

theorem bind {L M : A → Draw B} (h : Coupled R P Q)
    (k : ∀ x y, R x y → Coupled S (L x) (M y)) : Coupled S (P.bind L) (Q.bind M) := by
  obtain ⟨e, he⟩ := h
  have step (t : P.Tape) := k _ _ (he t).2
  unfold Coupled at step
  choose f hf using step
  refine ⟨Equiv.sigmaCongr e f, ?_⟩
  rintro ⟨t, u⟩
  exact ⟨congrArg₂ (· * ·) (he t).1 (hf t u).1, (hf t u).2⟩

theorem map {f g : A → B} (h : Coupled R P Q) (k : ∀ x y, R x y → S (f x) (g y)) :
    Coupled S (P.map f) (Q.map g) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun t => ⟨(he t).1, k _ _ (he t).2⟩⟩

theorem all [Fintype I] [DecidableEq I] {F G : I → Draw A} (h : ∀ i, Coupled R (F i) (G i)) :
    Coupled (fun x y => ∀ i, R (x i) (y i)) (Draw.all F) (Draw.all G) := by
  unfold Coupled at h
  choose e he using h
  refine ⟨Equiv.piCongrRight e, fun t => ⟨?_, fun i => (he i (t i)).2⟩⟩
  exact prod_congr rfl fun i _ => (he i (t i)).1

theorem expect {f g : A → ℝ} (h : Coupled R P Q) (k : ∀ x y, R x y → f x = g y) :
    P.expect f = Q.expect g := by
  obtain ⟨e, he⟩ := h
  exact Fintype.sum_equiv e _ _ fun t =>
    congrArg₂ (· * ·) (he t).1 (k _ _ (he t).2)

end Coupled

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

theorem SameProcess.draw {P Q : Process X Y A} {R : B → B → Prop} (h : SameProcess P Q)
    {v w : X → ℂ} (g : Phase v w) (uv : mass v = 1) (uw : mass w = 1)
    {f : P.Tape → B} {l : Q.Tape → B}
    (k : ∀ t u, P.value t = Q.value u → Phase (P.run v t) (Q.run w u) → R (f t) (l u)) :
    Coupled R (P.draw v uv f) (Q.draw w uw l) := by
  obtain ⟨e, he⟩ := h.records g
  exact ⟨e, fun t => ⟨(he t).2.weight, k t _ (he t).1 (he t).2⟩⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
