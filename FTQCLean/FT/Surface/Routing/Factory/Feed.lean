/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Ports

/-!
# The job outputs supplying Bell ancillas

The two patch sides use separate square jobs. Each rectangular
stage of each seed uses its own pair of strip jobs. The mapping
to physical job outputs is injective before any faults are drawn.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

abbrev SquareFeed (K r n k : ℕ) := PatchWire.Port K r n k × Bool × Bool × Q K
abbrev StripFeed (K r k : ℕ) := Seeds r k × Bool × Seed.Output K
abbrev Feed (K r n k : ℕ) := SquareFeed K r n k ⊕ StripFeed K r k

def job (n : ℕ) (x : StripFeed K r k) : Basis.Slot K r n k :=
  Job.strip x.1 x.2.2.1 x.2.1 (Growing.side x.2.2)

def point (n : ℕ) : (x : StripFeed K r k) → Job.Shape (job n x)
  | (_, _, ⟨_, .inl q⟩) => q
  | (_, _, ⟨_, .inr q⟩) => q

noncomputable def give : Feed K r n k → Leg K r n k
  | .inl (a, p, b, q) => produced (Job.ancilla a p b) q
  | .inr x => produced (job n x) (point n x)

theorem produced_tag (j : Basis.Slot K r n k) (q : Job.Shape j) :
    tag (produced j q) = .inr (.inr j) := rfl

theorem same_job {j l : Basis.Slot K r n k} {q : Job.Shape j} {v : Job.Shape l}
    (h : produced j q = produced l v) : j = l :=
  Sum.inr.inj (Sum.inr.inj (congrArg tag h))

theorem strip_unique {x y : StripFeed K r k}
    (h : give (n := n) (.inr x) = give (.inr y)) : x = y := by
  have e := same_job (j := job n x) (l := job n y) (q := point n x) (v := point n y) h
  rcases x with ⟨s, p, ⟨i, a|a⟩⟩ <;> rcases y with ⟨u, b, ⟨j, d|d⟩⟩ <;>
    simp only [job, Job.strip, Growing.side, Sum.inr.injEq, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true] at e
  · obtain ⟨rfl, rfl, rfl⟩ := e
    have t : a = d := (produced (n := n) (Job.strip s i p false)).injective h
    rw [t]
  obtain ⟨rfl, rfl, rfl⟩ := e
  have t : a = d := (produced (n := n) (Job.strip s i p true)).injective h
  rw [t]

theorem give_unique : Function.Injective (give (K := K) (r := r) (n := n) (k := k)) := by
  rintro (⟨a, p, b, q⟩|x) (⟨d, s, c, v⟩|y) h <;> rw [give, give] at h
  · have e := same_job h
    obtain ⟨rfl, rfl, rfl⟩ : a = d ∧ p = s ∧ b = c := by
      simpa only [Job.ancilla, Sum.inl.injEq, Prod.mk.injEq] using e
    obtain rfl : q = v := (produced (Job.ancilla a p b)).injective h
    rfl
  · exact (Sum.inl_ne_inr (same_job h)).elim
  · exact (Sum.inr_ne_inl (same_job h)).elim
  exact congrArg Sum.inr (strip_unique (n := n) (x := x) (y := y) h)

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
