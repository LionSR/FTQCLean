/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs

/-!
# Disjoint recoveries preceding the active operation in the matrix product

A spectator recovery returns the incoming logical state with a
permitted new Pauli frame on every branch. This holds for arbitrary
partners and arbitrary entanglement with the rest of the register.
The operand matching is used only for timing and separation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (EndDraw Frame Live MemTape)
open Relay (Packet Follows)
variable {m n w : ℕ}
variable {R : Type} {D : R → EndDraw m}

def Quiet (D : R → EndDraw m) (P : Run n m Unit) : Prop :=
  ∀ a : Frame n m, Live D a → ∀ ψ ∈ surfRegCode n m, ∀ t,
    ∃ b : Frame n m, Live D b ∧ ∃ c : ℂ, P.run (a.op *ᵥ ψ) t = c • b.op *ᵥ ψ

theorem Quiet.done (D : R → EndDraw m) : Quiet (n := n) D (Process.ret _ ()) :=
  fun a ha _ _ _ => ⟨a, ha, 1, by simp [Process.ret, Process.run]⟩

theorem Quiet.seq {P Q : Run n m Unit} (p : Quiet D P) (q : Quiet D Q) :
    Quiet D (P.thenDo Q) := by
  unfold Process.thenDo
  intro a ha ψ enc t
  obtain ⟨b, hb, c, e⟩ := p a ha ψ enc t.1
  obtain ⟨d, hd, u, f⟩ := q b hb ψ enc t.2
  refine ⟨d, hd, c * u, ?_⟩
  rw [Process.run_bind, e, Process.run_smul, f, mul_smul]

noncomputable def memory (s : Line m) {i j : Fin n} (h : i ≠ j) : Run n m Unit :=
  ⟨MemTape m m, fun _ => (), s.recover i j, s.recover_tp h⟩

theorem quiet_memory {s : Line m} {v : Relay.Row m} (ok : Valid D s v)
    {i j : Fin n} (ne : i ≠ j) : Quiet D (memory s ne) := by
  intro a ha ψ enc r
  let f := Memory.Extraction.DeviceDraw.memory v.base
  let b := a.place i j v.last.release
  have good : ¬ (Bell.account f (a.pair i j) v.last.arrive).Fails :=
    (not_or.mp (not_or.mp (ok.row.safe.pair (ha i) (ha j))).2).1
  have truth := Bell.align_resolves a b (Bell.recover_tp ne f v.last)
    ((Bell.account f (a.pair i j) v.last.arrive).resolves ne good)
    Bell.memView (Bell.recover_scale ne f v.last a)
  change MemTape m m at r
  obtain ⟨c, hc⟩ := truth.branch r
  obtain ⟨u, _, e⟩ := Initialization.reverse (ok.recover i j r)
  refine ⟨b, ok.row.live ha i j false, u * c, ?_⟩
  change s.recover i j r *ᵥ (a.op *ᵥ ψ) = _
  rw [e, Matrix.smul_mulVec, Bell.reframe a b (Bell.recover i j f v.last),
    hc ψ enc, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul]

/-- An arbitrary chronological serialization of a set of disjoint
pair recoveries. The concrete simultaneous layer uses the list of all
spectator pairs, in port order. -/
noncomputable def protect (e : Pairs n w) (s : Fin (w + 1) → Line m) :
    List (Fin (w + 1)) → Run n m Unit
  | [] => Process.ret _ ()
  | i :: is => (memory (s i) (e.apart i)).thenDo (protect e s is)

theorem quiet_protect (e : Pairs n w) (s : Fin (w + 1) → Line m)
    (v : Fin (w + 1) → Relay.Row m) (ok : ∀ i, Valid D (s i) (v i)) (l : List (Fin (w + 1))) :
    Quiet D (protect e s l) := by
  induction l with
  | nil => rw [protect]; exact .done _
  | cons i l ih => rw [protect]; exact (quiet_memory (ok i) _).seq ih

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
