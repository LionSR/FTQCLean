/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceInitSquare

/-!
# A noisy Y resource from the folded phase circuit

The single-qubit outputs use the first mark at the site. The later
leg of a CZ uses the second mark at that same site. The mark on this
layer is applied after the gate.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Bell (pa Mask)
open SurfaceUniversal SurfaceGrowth PatchRegister

variable {m : ℕ}
open Memory.Extraction (Stamp)
open Bell (Contact Single)

namespace Fold

noncomputable def leg (f : Site m → Stamp) (u : SurfaceQubit m) : F2 × F2 :=
  if lead u then (f (owner u)).1 else (f (owner u)).2

theorem both (f : Site m → Stamp) (i : Site m) (ne : i.val ≠ tau m i.val) :
    leg f i.val = (f i).1 ∧ leg f (tau m i.val) = (f i).2 := by
  have h : ¬ lead (tau m i.val) := by
    intro h
    rw [lead, F2.vec_add_self] at h
    exact ne ((Fintype.equivFin _).injective (le_antisymm i.property h))
  simp only [leg, left, i.property, h, same, ↓reduceIte, and_self]

noncomputable def mask (f : Site m → Stamp) : Single m :=
  (fun p => (leg f p).1, fun p => (leg f p).2)

noncomputable def finish (f : Site m → Stamp) (u : Square m) : Square m where
  ket := pa (mask f) *ᵥ (layer m *ᵥ u.ket)
  unit := by rw [Register.mass_isometry (Bell.pa_iso _), mass_layer, u.unit]

noncomputable def resulting (f : Site m → Stamp) (a : Single m) := mask f + move a

theorem delivered (f : Site m → Stamp) (u : Square m) (a : Single m)
    (h : Scanned.Phase u.ket (pa a *ᵥ Target.ket m .plus)) :
    Scanned.Phase (finish f u).ket (pa (resulting f a) *ᵥ Target.ket m .y) := by
  have e := (Scanned.Phase.refl (layer m)).apply h
  rw [push, makes_y] at e
  have t : Scanned.Phase (layer m *ᵥ u.ket) (pa (move a) *ᵥ Target.ket m .y) :=
    chain e (reverse ⟨_, Pauli.normSq_phaseChar _, rfl⟩)
  exact chain (displace (mask f) t) (phase_pair _ _ _)

noncomputable def contact (m : ℕ) :
    Contact (SurfaceQubit m ⊕ Site m) (SurfaceQubit m) 3 2 where
  toRel s p := s = .inl p ∨ s = .inl (tau m p) ∨ s = .inr (owner p)
  sources p := by
    refine ⟨{.inl p, .inl (tau m p), .inr (owner p)}, ?_, fun x h => by simpa using h⟩
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _)
  targets s := by
    cases s with
    | inl p =>
      refine ⟨{p, tau m p}, (card_insert_le _ _).trans (by simp), ?_⟩
      intro q h
      rcases h with h|h|h
      · exact mem_insert.mpr (Or.inl (Sum.inl.inj h).symm)
      · rw [Sum.inl.inj h, F2.vec_add_self]
        simp
      contradiction
    | inr i =>
      refine ⟨{i.val, tau m i.val}, (card_insert_le _ _).trans (by simp), ?_⟩
      intro q h
      rcases h with h|h|h
      · contradiction
      · contradiction
      simpa using (wires q i).mp (Sum.inr.inj h).symm

theorem locality {Ω : Type} {s : Ω → Finset (SurfaceQubit m ⊕ Site m)}
    {a : Ω → Single m} {f : Ω → Site m → Stamp}
    (input : ∀ ω u, u ∈ support (a ω) → Sum.inl u ∈ s ω)
    (pulse : ∀ ω i, f ω i ≠ 0 → Sum.inr i ∈ s ω) (ω : Ω) :
    support (resulting (f ω) (a ω)) ⊆ (contact m).reached s ω := by
  intro p h
  by_cases hp : p ∈ support (a ω)
  · exact Contact.sees _ _ (input _ _ hp) (.inl rfl)
  by_cases ht : tau m p ∈ support (a ω)
  · exact Contact.sees _ _ (input _ _ ht) (.inr (.inl rfl))
  by_cases hf : f ω (owner p) = 0
  · have he : leg (f ω) p = 0 := by simp [leg, hf]
    simp only [support, mem_union, F2.mem_support, not_or, not_not] at hp ht
    simp [support, resulting, mask, move, he, hp.1, hp.2, ht.1] at h
  exact Contact.sees _ _ (pulse _ _ hf) (.inr (.inr rfl))

end Fold

end LatticeSurgery.Seam.Parallel.Initialization
