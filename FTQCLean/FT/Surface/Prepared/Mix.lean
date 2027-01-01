/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Base

/-!
# Combining the two physical sources of a Bell input mark

Extend a residual only at the destination assigned to its wire.
A later wait can carry a second Pauli there. The two labels add in
the binary representation. Their phase is dealt with by the circuit
identity, independently of the probability bound.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Scanned.Wiring (Used)
open Bell (Pulse Endpoint)

namespace Route

variable {K : ℕ} {Ω A B : Type}

abbrev Errors (K : ℕ) (A B : Type) := ∀ j : Job K A B, Bell.Mask (Job.Shape j)

variable (d : Errors K A B)

def signal (x : Point K A B) : Stamp := (((d x.1).1 x.2, (d x.1).2 x.2), 0)

noncomputable def delta : End K A B → Stamp := Function.extend bundle (signal d) 0

theorem delta_at (j : Job K A B) (u : Job.Shape j) :
    delta d ((index j, point j u), pulse j) = (((d j).1 u, (d j).2 u), 0) :=
  bundle.injective.extend_apply (signal d) 0 ⟨j, u⟩

theorem delta_off (i : LineIndex K A B) (u : Patches (K + 1)) (t : Pulse)
    (h : ∀ j, index j = i → pulse j ≠ t) : delta d ((i, u), t) = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨⟨j, v⟩, e⟩
  exact h j (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2

theorem after_input (i : LineIndex K A B) (real : ∀ a z, i ≠ aux a z)
    (u : Patches (K + 1)) (t : Pulse) (hp : t ≠ .plus) (hz : t ≠ .zero) :
    delta d ((i, u), t) = 0 := by
  apply delta_off
  rintro (⟨a, ⟨_|_, _⟩|z⟩|⟨_, _, _|_, _⟩) e
  · exact hz.symm
  · exact hp.symm
  · exact (real a z e.symm).elim
  · exact hz.symm
  exact hp.symm

theorem only_feedback (a : A) (z : Extra) (u : Patches (K + 1)) (t : Pulse)
    (ht : t ≠ .feedback) : delta d ((aux a z, u), t) = 0 := by
  apply delta_off
  rintro (⟨a, x|x⟩|b) e
  · cases (Prod.mk.inj (Sum.inl.inj e)).2
  · exact ht.symm
  exact (Sum.inr_ne_inl e).elim

noncomputable def adjusted (L : Address K A B → Stamp) : Address K A B → Stamp
  | .inl (.inr e) => L (cell e) + delta d e
  | x => L x

variable [Fintype A] [Fintype B]

noncomputable def defects := univ.sigma fun j => Initialization.support (d j)

noncomputable def addPath (s : Finset (Address K A B)) := s ∪ (defects d).map wire

theorem delta_seen (s : Finset (Address K A B)) (e : End K A B)
    (h : delta d e ≠ 0) : cell e ∈ addPath d s := by
  by_cases he : ∃ x, bundle x = e
  · obtain ⟨⟨j, u⟩, rfl⟩ := he
    change delta d ((index j, point j u), pulse j) ≠ 0 at h
    rw [delta_at] at h
    refine mem_union_right _ (mem_map_of_mem wire (a := ⟨j, u⟩)
      (mem_sigma.mpr ⟨mem_univ _, ?_⟩))
    simp only [Initialization.support, mem_union, F2.mem_support]
    exact or_iff_not_imp_left.mpr fun hu hv => h (by simp [not_not.mp hu, hv])
  exact (h (Function.extend_apply' _ _ _ he)).elim

theorem plain (s : Finset (Address K A B)) (x : Address K A B)
    (h : ∀ e, cell e ≠ x) : x ∈ addPath d s ↔ x ∈ s := by
  refine ⟨fun hx => ?_, mem_union_left _⟩
  rcases mem_union.mp hx with he|he
  · exact he
  obtain ⟨y, _, hy⟩ := mem_map.mp he
  exact (h (bundle y) hy).elim

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
