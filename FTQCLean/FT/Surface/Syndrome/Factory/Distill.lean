/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Column
import FTQCLean.FT.Surface.Syndrome.Factory.Born

/-!
# A complete physical 15-to-1 candidate

All fifteen consumed columns and the four checks use physical sweeps
and gate matrices on the six-patch register. Discarding the spectators
keeps their records in the private tape. The code test uses the
unnormalized result of the entire run.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister


open Logical

variable {m : ℕ}

noncomputable def probe (D : ProbeAddr → Row m) (i : Fin 4) :
    Realization (Factory.probe (fun j => devices (D j)) i) :=
  (execute (Logical.Gate.had i.succ).gadget (fun j => D (i, .inl j))).seq
    (act (D (i, .inr ())) (.read i.succ.succ .zero))

noncomputable def probes (D : ProbeAddr → Row m) (l : List (Fin 4)) :
    Realization (Factory.probes (fun j => devices (D j)) l) := by
  induction l with
  | nil => rw [Factory.probes]; exact Realization.same _
  | cons i l ih =>
    rw [Factory.probes]
    refine ih.bind (fun y => ?_)
    refine (probe D i).bind (fun b => ?_)
    exact Realization.same _

abbrev Panel (m : ℕ) := Addr → DeviceDraw m

noncomputable def ports (D : Panel m) : Addr → Device m := fun j => DeviceDraw.device (D j)

noncomputable def round (D : Panel m) (p : Children m) :
    Realization (Factory.round (ports D) p) :=
  (accumulate (fun j a => D (.inl (.inl j, a))) p univ.toList).seq
    (probes (fun j a => D (.inl (.inr j, a))) univ.toList)

noncomputable def raw (D : Panel m) (p : Children m) :
    Realization (Factory.raw (ports D) p) :=
  (round D p).bind (L := takeTarget m) (fun _ => Realization.same _)

noncomputable def candidate (D : Panel m) (p : Children m) :=
  (raw D p).draw (encode m prep) (initial_mass m)

theorem candidate_eq (D : Panel m) (p : Children m) :
    candidate D p = Factory.candidate (ports D) p :=
  (raw D p).draw_eq _ _

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
