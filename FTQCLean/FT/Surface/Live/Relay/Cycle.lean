/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Command

/-!
# Factory sweeps, padding and consumption

As in the protected schedule, each cycle has one active port and
three ports performing memory on a disjoint cover of the six live
patches. A short branch keeps running all of its reserved sweeps.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Memory.Extraction (DeviceDraw)

variable {m n k : ℕ} {R : Type} {D : R → EndDraw m}

abbrev Ports (m : ℕ) := Fin 4 → Row m
abbrev Cycles (m k : ℕ) := Fin k → Ports m

def Valid (D : R → EndDraw m) (s : Ports m) : Prop := ∀ j, (s j).Valid D

noncomputable def devices (s : Ports m) : Cycle m := fun i => (s i).compare

noncomputable def pair (s : Ports m) (n : ℕ) (i : Fin 3) : Run n m Unit :=
  if h : 2 * i.val + 1 < n then
    let f := DeviceDraw.memory (s i.succ).base
    let d := (s i.succ).last
    ⟨MemTape m m, fun _ => (), recover (Cycle.left n i h) (Cycle.right n i h) f d,
      recover_tp (Cycle.distinct n i h) f d⟩
  else Process.ret _ ()

noncomputable def sweep (s : Ports m) (n : ℕ) : Run n m Unit :=
  (pair s n 0).thenDo ((pair s n 1).thenDo (pair s n 2))

noncomputable def act (s : Ports m) (a : Act n) : Run n m F2 :=
  (sweep s n).thenDo (command (s 0) a)

noncomputable def padding (n : ℕ) : (k : ℕ) → Cycles m k → Run n m Unit
  | 0, _ => Process.ret _ ()
  | k + 1, s => (sweep (s 0) n).thenDo (padding n k fun i => s i.succ)

noncomputable def execute : {k : ℕ} → Gadget n k → Cycles m k → Run n m Unit
  | k, .halt, s => padding n k s
  | _, .step a next, s => (act (s 0) a).bind fun b => execute (next b) (fun i => s i.succ)

noncomputable def consume (s : Cycles m 8) (i : Fin n) (p : Packet m) : Run (n + 1) m Unit :=
  (sweep (s 0) (n + 1)).thenDo <| (load (s 0 0) p n).thenDo <|
    (act (s 1) (.merge (zz i))).bind fun b =>
      execute (afterZZ i b) (fun j => s j.succ.succ)

section Proof

variable {s : Ports m}

theorem pair_follows (ok : Valid D s) (n : ℕ) (i : Fin 3) :
    Follows D (pair s n i) ((devices s).pair n i) := by
  rw [pair, Cycle.pair]
  by_cases fit : 2 * i.val + 1 < n
  · simp only [dite_eq_left fit]
    intro a ha ψ enc r nz
    let u := s i.succ
    let f := DeviceDraw.memory u.base
    let j := Cycle.left n i fit
    let l := Cycle.right n i fit
    have ne : j ≠ l := Cycle.distinct n i fit
    let b := a.place j l u.last.release
    have h := ok i.succ
    have good : ¬ (account f (a.pair j l) u.last.arrive).Fails :=
      (not_or.mp (not_or.mp (h.safe.pair (ha j) (ha l))).2).1
    have left := align_resolves a b (recover_tp ne f u.last)
      ((account f (a.pair j l) u.last.arrive).resolves ne good)
      memView (recover_scale ne f u.last a)
    have right := u.compare.memory.resolves ne (not_or.mp (not_or.mp h.clear).2).1
    change MemTape m m at r
    change recover j l f u.last r *ᵥ (a.op *ᵥ ψ) ≠ 0 at nz
    obtain ⟨t, _, he, hc⟩ := match_sector left right enc b r nz (reframe a b _ r ψ)
    exact ⟨t, rfl, he, b, h.live ha j l false, hc⟩
  · simp only [dite_eq_right fit]
    exact Follows.same _

theorem sweep_follows (ok : Valid D s) (n : ℕ) :
    Follows D (sweep s n) ((devices s).sweep n) :=
  (pair_follows ok n 0).seq ((pair_follows ok n 1).seq (pair_follows ok n 2))

theorem act_follows (ok : Valid D s) (a : Act n) :
    Follows D (act s a) ((devices s).act a) :=
  (sweep_follows ok n).seq (command_follows (ok 0) a)

theorem padding_follows (n : ℕ) (k : ℕ) (s : Cycles m k) (ok : ∀ i, Valid D (s i)) :
    Follows D (padding n k s) (Cycle.padding n k fun i => devices (s i)) := by
  induction k with
  | zero => rw [padding, Cycle.padding]; exact Follows.same _
  | succ k ih =>
    rw [padding, Cycle.padding]
    exact (sweep_follows (ok 0) n).seq (ih (fun i => s i.succ) fun i => ok _)

theorem execute_follows (G : Gadget n k) (s : Cycles m k) (ok : ∀ i, Valid D (s i)) :
    Follows D (execute G s) (Cycle.execute G fun i => devices (s i)) := by
  induction G with
  | halt => rw [execute, Cycle.execute]; exact padding_follows _ _ _ ok
  | step a next ih =>
    rw [execute, Cycle.execute]
    refine Follows.bind (act_follows (ok 0) a) ?_
    exact fun b => ih b (fun i => s i.succ) fun i => ok _

theorem consume_follows (s : Cycles m 8) (ok : ∀ i, Valid D (s i)) (i : Fin n)
    {p : Packet m} {q : Patch m} (hp : p.Carries D q) :
    Follows D (consume s i p) (Factory.consume (fun j => devices (s j)) i q) := by
  unfold consume Factory.consume
  refine (sweep_follows (ok 0) _).seq ((load_follows (ok 0 0) hp _).seq ?_)
  refine Follows.bind (act_follows (ok 1) _) ?_
  exact fun b => execute_follows (afterZZ i b) (fun j => s j.succ.succ) fun j => ok _

end Proof

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
