/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.PairedScript
import FTQCLean.FT.AharonovBenOr.Network.Induction.Batch

/-!
# A paired batch at each position of a block

The assembly order is transported through the same bijection of
physical columns. No ordering of the abstract positions is required.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

namespace PairedScript

open Program

variable {M : Layout Q X} {N : Layout Q Y} {L : Layout Q Z} {R : Companion G}
  {u : Program G M N} {v : Program G M L} {t : ℕ}

theorem stripes (h : PairedScript R u.net v.net) (hu : u.time = t) (hv : v.time = t)
    (n : ℕ) :
    PairedScript R
      (Batch.stripes n (fun _ => u) (fun _ => hu)).program.net
      (Batch.stripes n (fun _ => v) (fun _ => hv)).program.net := by
  have base : PairedScript R
      (Batch.single (fun _ => u) (fun _ => hu)).program.net
      (Batch.single (fun _ => v) (fun _ => hv)).program.net :=
    h.ports (Wiring.only M).ports.symm (Wiring.only N).ports.symm (Wiring.only L).ports.symm
  induction n with
  | zero => exact base
  | succ n ih =>
    exact (ih.par base).ports (Wiring.append (stripe n) Unit M).ports.symm
      (Wiring.append (stripe n) Unit N).ports.symm (Wiring.append (stripe n) Unit L).ports.symm

theorem batch (h : PairedScript R u.net v.net) (hu : u.time = t) (hv : v.time = t)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    PairedScript R
      (Batch.assemble (fun _ : I => u) (fun _ => hu)).program.net
      (Batch.assemble (fun _ : I => v) (fun _ => hv)).program.net := by
  let : Nonempty (Ports.of I).Carrier := inferInstanceAs (Nonempty I)
  let e := stripeOrder (Ports.of I)
  exact (stripes h hu hv _).ports (Wiring.reindex e M).ports.symm
    (Wiring.reindex e N).ports.symm (Wiring.reindex e L).ports.symm

end PairedScript

end

end FTQCLean.AharonovBenOr.LevelReduction
