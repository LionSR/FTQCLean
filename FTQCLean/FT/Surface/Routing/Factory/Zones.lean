/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Plant

/-!
# Disjoint physical regions in the retry tree

Each of the three candidates has its own computation and fifteen
child regions. The child's output crosses exactly one boundary
from production to its sequence of standby memories.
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

namespace PatchWire

open Calendar (Key)

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Plant

def tag : Node (d + 1) → Retry × Option QRM15Point
  | .inl (c, .inl (.inl _)) => (c, none)
  | .inl (c, .inl (.inr (u, _))) | .inl (c, .inr (u, _)) | .inr (c, u, _) => (c, some u)

variable (P : Plant K r n k t (d + 1))

def area (c : Retry) (v : Option QRM15Point) : Region K r n k :=
  {x | ∃ z, tag z = (c, v) ∧ P.name z = x}

def attempt (c : Retry) : Region K r n k :=
  {x | ∃ z, (tag z).1 = c ∧ P.name z = x}

def stand (c : Retry) (u : QRM15Point) : Region K r n k :=
  Set.range (fun i => Sum.inl (P.line c (.inr (u, i))))

theorem within_area (c : Retry) (v : Option QRM15Point) : P.area c v ⊆ P.attempt c := by
  rintro _ ⟨a, e, rfl⟩
  exact ⟨a, congrArg Prod.fst e, rfl⟩

theorem within_plant (c : Retry) : P.attempt c ⊆ P.region := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

theorem apart (c : Retry) : Pairwise fun i j => Disjoint (P.area c i) (P.area c j) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
  obtain rfl := P.name.injective e
  exact h (Prod.mk.inj (a.symm.trans b)).2

theorem retries : Pairwise fun i j => Disjoint (P.attempt i) (P.attempt j) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
  obtain rfl := P.name.injective e
  exact ne (a.symm.trans b)

theorem active (c : Retry) (a : ActiveAddr) (i : Fin 4) :
    Sum.inl (P.line c (.inl (a, i))) ∈ P.area c none :=
  ⟨.inl (slot d c (.inl (a, i))), rfl, rfl⟩

theorem store_area (c : Retry) (u : QRM15Point) : P.stand c u ⊆ P.area c (some u) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨.inl (slot d c (.inr (u, i))), rfl, rfl⟩

theorem inside (c : Retry) (u : QRM15Point) : (P.sub c u).region ⊆ P.area c (some u) := by
  rintro _ ⟨(a|s), rfl⟩
  · exact ⟨.inl (Relay.Tree.branch d c u a), rfl, rfl⟩
  exact ⟨.inr (child d c u s), rfl, rfl⟩

theorem apart_store (c : Retry) (u : QRM15Point) :
    Disjoint (P.sub c u).region (P.stand c u) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨(a|s), rfl⟩ ⟨i, e⟩
  · exact Sum.inl_ne_inr (Prod.mk.inj (P.port.injective (Sum.inl.inj e))).2
  exact Sum.inl_ne_inr e

end Plant

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
