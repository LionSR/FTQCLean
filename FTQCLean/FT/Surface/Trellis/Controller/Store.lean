/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Bank

/-!
# One bank transition per elementary layer

An active job overwrites its cell once, starting from the reset
state on the first layer. No job ever has to recover another
job's state. The only external input to a transition is the
current layer of each active port.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Buffered.Feedback (active no_alias address)

namespace MemoryBank

variable {K r n k : ℕ}

variable (A : Readers K r n k) (c : Packing A) (u : Reports K r n k)

noncomputable def clock (j : Basis.Slot K r n k) (a : (Job.circuit j).Event) :=
  (Timed.Calendar.jobTime j a).val

noncomputable def write (s : Store K r n) (t : ℕ) (j : Basis.Slot K r n k) : Cell K :=
  c j ((A j).react (clock j) (u j) (t - beginAt j)
    (if t = beginAt j then (A j).start else unpack A c j (s (tag j))))

def blank (K : ℕ) : Cell K := ⟨0, by positivity⟩

noncomputable def advance (s : Store K r n) (t : ℕ) : Store K r n := by
  classical
  exact fun e => if h : ∃ j : Basis.Slot K r n k, Buffered.Feedback.active j t ∧ tag j = e then
    write A c u s t h.choose else blank K

noncomputable def bank : ℕ → Store K r n
  | 0 => fun _ => blank K
  | t + 1 => advance A c u (bank t) t

theorem written (s : Store K r n) (t : ℕ) (j : Basis.Slot K r n k)
    (h : Buffered.Feedback.active j t) :
    advance A c u s t (tag j) = write A c u s t j := by
  unfold advance
  split
  · next h' => rw [exclusive h'.choose_spec.1 h h'.choose_spec.2]
  next h' => exact (h' ⟨j, h, rfl⟩).elim

theorem at_time (j : Basis.Slot K r n k) (a : ℕ) (pos : 0 < a)
    (le : beginAt j + a ≤ due j) :
    unpack A c j (bank A c u (beginAt j + a) (tag j)) = (A j).elapsed (clock j) (u j) a := by
  induction a with
  | zero => omega
  | succ a ih =>
    have hj : Buffered.Feedback.active j (beginAt j + a) := ⟨by omega, by omega⟩
    rw [← Nat.add_assoc, bank, written A c u _ _ _ hj, write, unpack_eq,
      Nat.add_sub_cancel_left, Trellis.Reader.elapsed]
    by_cases e : a = 0
    · simp [e, Trellis.Reader.elapsed]
    rw [ite_eq_right (by omega), ih (by omega) (by omega)]

def Past (v : Reports K r n k) (t : ℕ) : Prop :=
  ∀ (j : Basis.Slot K r n k) (a : (Job.circuit j).Event),
    Epoch.time (.inr (.inr ⟨j, a⟩)) < t → u j a = v j a

theorem causal (v : Reports K r n k) (t : ℕ) (h : Past u v t) :
    bank A c u t = bank A c v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := ih fun j a ha => h j a (Nat.lt_succ_of_lt ha)
    rw [bank, bank, e]
    funext x
    unfold advance
    split
    · next hx =>
      have p : (A hx.choose).react (clock hx.choose) (u hx.choose) (t - beginAt hx.choose) =
          (A hx.choose).react (clock hx.choose) (v hx.choose) (t - beginAt hx.choose) := by
        apply Trellis.Reader.present
        intro a ha
        apply h
        rw [job_time]
        have := hx.choose_spec.1.1
        unfold clock at ha
        omega
      simp only [write, p]
    rfl

end MemoryBank

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
