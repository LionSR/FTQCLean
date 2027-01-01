/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Average

/-!
# One pair assignment for the entire instruction

In a gate or a merge the matrix product lists spectator recoveries
before the action on the remaining two operands. In a read the last
recovery includes the measured patch. Its destructive read will be
combined with that recovery's final pulse.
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

open Bell (Follow Homogeneous Agrees)

abbrev Bank (m w : ℕ) := Fin (w + 2) → Line m

def spectators (w : ℕ) : List (Fin (w + 1)) := (List.finRange w).map Fin.succ

def prior (w : ℕ) : Act n → List (Fin (w + 1))
  | .read .. => spectators w ++ [0]
  | _ => spectators w

def active (w : ℕ) : Act n → List (Fin (w + 1))
  | .read .. => []
  | _ => [0]

theorem covers (w : ℕ) (a : Act n) :
    (prior w a ++ active w a).Perm (List.finRange (w + 1)) := by
  have p : (spectators w ++ [0]).Perm (List.finRange (w + 1)) := by
    rw [List.finRange_succ]
    exact List.perm_append_singleton ..
  cases a with
  | read => rw [prior, active, List.append_nil]; exact p
  | gate | merge => exact p

theorem exclusive (w : ℕ) (a : Act n) : (prior w a ++ active w a).Nodup :=
  (covers w a).nodup_iff.mpr (List.nodup_finRange _)

theorem once (size : n = (w + 1) * 2) (a : Act n) (i : Fin n) :
    ∃! u, u.1 ∈ prior w a ++ active w a ∧ Pairs.plan size a u = i := by
  obtain ⟨v, hv, un⟩ := (Pairs.plan size a).partition i
  exact ⟨v, ⟨(covers w a).mem_iff.mpr (by simp), hv⟩, fun _ h => un _ h.2⟩

variable (size : n = (w + 1) * 2)

noncomputable def guards (s : Bank m w) (a : Act n) : Run n m Unit :=
  protect (Pairs.plan size a) (fun i => s i.succ) (prior w a)

noncomputable def layer (s : Bank m w) (p : Packet m) (a : Act n) : Run n m F2 :=
  (guards size s a).thenDo (liftInstrument (actual (s 0) p a))

noncomputable def instrument (P : Run n m F2) : Register.Instrument n m :=
  ⟨P.Tape, P.op, P.value, P.tp⟩

theorem guards_quiet (s : Bank m w) (v : Fin (w + 2) → Relay.Row m)
    (ok : ∀ i, Valid D (s i) (v i)) (a : Act n) : Quiet D (guards size s a) :=
  quiet_protect _ _ (fun i => v i.succ) (fun i => ok i.succ) _

theorem eval_eq (s : Bank m w) (p : Packet m) (a : Act n) (C : Follow n m)
    (ψ : SurfReg n m → ℂ) :
    (instrument (layer size s p a)).eval C ψ =
      ∑ t, (actual (s 0) p a).eval C ((guards size s a).run ψ t) := by
  simp only [instrument, layer, liftInstrument, Instrument.eval, Process.thenDo,
    Process.bind, Process.run, Matrix.mulVec_mulVec]
  exact Fintype.sum_sigma _

theorem agrees (s : Bank m w) (v : Fin (w + 2) → Relay.Row m)
    (ok : ∀ i, Valid D (s i) (v i)) {p : Packet m} (supply : p.Good D)
    (a : Act n) {b : Frame n m} (hb : Live D b) {C V : Follow n m}
    (hc : Homogeneous C) (hv : Homogeneous V) (next : ∀ d, Live D d → Agrees d C V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (instrument (layer size s p a)).eval C (b.op *ᵥ ψ) = (a.ideal m).eval V ψ := by
  rw [eval_eq]
  refine (guards_quiet size s v ok a).average hb (C := (actual (s 0) p a).eval C) ?_ enc
    (fun _ h => Prepared.agrees (ok 0) supply a h hc hv next enc)
  intro c φ
  unfold Homogeneous at hc
  simp only [Instrument.eval, Matrix.mulVec_smul, hc, Finset.mul_sum]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
