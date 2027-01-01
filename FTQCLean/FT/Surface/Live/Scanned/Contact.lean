/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Port

/-!
# Simultaneous spread for merged extraction, storage and feedback

The effective surgery image is an intermediate witness cover. It
is never assigned a new independent noise rate. One original fault
can touch at most seventeen sites even when both Pauli components
are present. The two source families have disjoint physical tags.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay.Ledger
open Memory.Extraction (instruction)

namespace Wiring

variable {Ω A B : Type} {K : ℕ}

open scoped Classical in
theorem source {X Y : Type} [Fintype Y] {s f : ℕ} {R : Contact X Y s f}
    {path : Ω → Finset X} {v : Y} {ω : Ω} (h : v ∈ R.reached path ω) :
    ∃ x ∈ path ω, R.toRel x v := (mem_filter.mp h).2

def target : Node K ↪ Layout.Instruction (K + 1) :=
  Merged.address.trans (Layout.left _ _)

def atPort (c : Relay.Ledger.Choice K A B) : Index K A B := .inl c.1

noncomputable def routes (c : Relay.Ledger.Choice K A B) :=
  Port.relation K (atPort c) c.2.1 c.2.2

noncomputable def relation (c : Relay.Ledger.Choice K A B) :=
  (Merged.Routing.rename (routes c) (devicePort c.1) (.refl _)).beside
    (Merged.Routing.rename (Merged.contacts (K + 1) (K + 1)) (Layout.fix c.1) target)

theorem direct (c : Relay.Ledger.Choice K A B) (o : Op K) (v : Layout.Instruction (K + 1))
    (h : (routes c).toRel (.inl (oldSlot o)) v) : v = Sum.inl o := by
  change (Sum.inl o, Memory.Extraction.single) ∈ (instruction (K + 1)).sources v at h
  have b := (instruction (K + 1)).symm (mem_product.mp h).1
  change v ∈ ({o} : Finset (Op K)).map (Layout.left _ _) at b
  obtain ⟨w, hw, rfl⟩ := mem_map.mp b
  obtain rfl := mem_singleton.mp hw
  rfl

theorem matching (c : Relay.Ledger.Choice K A B) (x : DeviceSpace (K + 1) (Index K A B))
    {a : A} {o : Op K} (eq : devicePort c.1 x = oldLink a o) :
    a = c.1 ∧ x = Sum.inl (oldSlot o) := by
  rcases x with x|x
  · obtain ⟨e, rfl⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj eq))
    exact ⟨e.symm, rfl⟩
  · contradiction

variable [Fintype A] [Fintype B]
    (path : Ω → Finset (All K A B))

theorem reached_sub (c : Relay.Ledger.Choice K A B) (ω : Ω) :
    (routes c).reached (portPath (reduced path) c.1) ω ⊆ (relation c).reached path ω := by
  intro v hv
  obtain ⟨x, hx, e⟩ := source hv
  rcases classify path ω _ ((mem_restrict ..).mp hx) with h|⟨a, o, ho, eq⟩
  · exact Contact.sees _ path h ⟨x, v, rfl, rfl, e⟩
  obtain ⟨rfl, rfl⟩ := matching c x eq
  obtain rfl := direct c o v e
  obtain ⟨u, hu, rfl⟩ := mem_map.mp ho
  obtain ⟨l, hl, he⟩ := source hu
  exact Contact.sees _ path ((mem_restrict ..).mp hl) ⟨l, u, rfl, rfl, he⟩

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
