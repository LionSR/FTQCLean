/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Contact

/-!
# Removing the old projective slots preserves the sufficient rate

Merged sites and memory sites have disjoint extraction sources.
At a merged site the old direct address is absent from the ledger.
This gives the same worst-case source count as for memory.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay.Ledger

namespace Wiring

variable {Ω A B : Type} {K : ℕ}

def Used (x : All K A B) := ∀ a o, x ≠ Sum.inl (oldLink a o)

abbrev Slot (K : ℕ) (A B : Type) := {x : All K A B // Used x}

noncomputable def old (c : Relay.Ledger.Choice K A B) :=
  Merged.Routing.rename (routes c) (devicePort c.1) (.refl _)

noncomputable def new (a : A) (K : ℕ) :=
  Merged.Routing.rename (Merged.contacts (K + 1) (K + 1)) (Layout.fix a) target

def feedback (c : Relay.Ledger.Choice K A B) :=
  Merged.Routing.rename
    (Bell.connections (.refl (Layout.Instruction (K + 1))) (atPort c) c.2.1 c.2.2)
    (Layout.right (Base K A B) _) (.refl _)

theorem old_source (c : Relay.Ledger.Choice K A B) {x : Old K A B} {o : Op K}
    (admitted : Used (Sum.inl x)) (h : (old c).toRel x (.inl o)) :
    (feedback c).toRel x (.inl o) := by
  obtain ⟨e, v, rfl, hv, h⟩ := h
  change Sum.inl o = v at hv
  subst v
  cases e with
  | inr l => exact ⟨l, _, rfl, rfl, h⟩
  | inl l =>
    have b := (mem_product.mp h).1
    change ((Port.table (K + 1)).place l).1 ∈
      ({o} : Finset (Op K)).map (Layout.left _ _) at b
    obtain ⟨u, hu, eq⟩ := mem_map.mp b
    have eu := mem_singleton.mp hu
    subst u
    change Sum.inl o = ((Port.table (K + 1)).place l).1 at eq
    rcases l with l|l
    · change Sum.inl o = Sum.inl l at eq
      have el := Sum.inl.inj eq
      subst l
      exact (admitted c.1 o rfl).elim
    · contradiction

/-- An effective slot is either in the merge or outside it.
In either case there are at most 357 extraction or readout
sources and at most 77 terminal sources, including the origins. -/
noncomputable def tight (c : Relay.Ledger.Choice K A B) :
    Contact (All K A B) (Layout.Instruction (K + 1)) (357 + 7 * Fintype.card Bell.Pulse) 17 where
  toRel x y := (relation c).toRel x y ∧ Used x
  sources y := by
    cases y with
    | inl o =>
      obtain ⟨l, sl, hl⟩ := (feedback c).sources (.inl o)
      obtain ⟨r, sr, hr⟩ := (new c.1 K).sources (.inl o)
      refine ⟨l.disjSum r, ?_, ?_⟩
      · rw [card_disjSum, Nat.add_comm]
        exact Nat.add_le_add sr sl
      rintro (x|x) ⟨h, u⟩
      · exact inl_mem_disjSum.mpr (hl x (old_source c u h))
      · exact inr_mem_disjSum.mpr (hr x h)
    | inr v =>
      obtain ⟨l, sl, hl⟩ := (old c).sources (.inr v)
      refine ⟨l.map (Layout.left _ _), by rwa [card_map], ?_⟩
      rintro (x|x) ⟨h, _⟩
      · exact mem_map_of_mem _ (hl x h)
      · obtain ⟨_, _, _, eq, _⟩ := h
        contradiction
  targets x := by
    obtain ⟨s, hs, hit⟩ := (relation c).targets x
    exact ⟨s, hs, fun y h => hit y h.1⟩

def Admitted (path : Ω → Finset (All K A B)) := ∀ ω, ∀ x ∈ path ω, Used x

theorem covered [Fintype A] [Fintype B] (path : Ω → Finset (All K A B))
    (h : Admitted path) (c : Relay.Ledger.Choice K A B) (ω : Ω) :
    (routes c).reached (portPath (reduced path) c.1) ω ⊆ (tight c).reached path ω := by
  intro v hv
  obtain ⟨x, hx, e⟩ := source (reached_sub path c ω hv)
  exact Contact.sees _ path hx ⟨e, h _ _ hx⟩

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
