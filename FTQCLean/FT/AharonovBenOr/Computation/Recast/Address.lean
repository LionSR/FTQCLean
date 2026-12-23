/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Events
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Naming

/-!
# Matching the two canonical procedure address spaces
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

open Script

/-- An equivalence of occurrence trees, before the independent choices
of numerical slots made by the two physical schedules. -/
theorem SameSites.address {u : Script G A B} {v : Script H A B} (h : SameSites u v) :
    ∃ e : (tag u).keys ≃ (tag v).keys,
      ∀ (n : ℕ) (x : (tag u).keys → Fin n) (y : (tag v).keys → Fin n),
        (∀ j, x j = y (e j)) → SameSites (name u x) (name v y) := by
  induction h with
  | gate j g a i o eq =>
    refine ⟨Equiv.refl _, fun n x y h => ?_⟩
    change SameSites (.gate (x ()) g) ((Net.gate (y ()) a).wires i o)
    rw [h ()]
    exact .gate _ _ _ _ _ eq
  | seq _ _ h k =>
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := k
    refine ⟨Equiv.sumCongr e f, fun n x y h => ?_⟩
    rw [name_seq, name_seq]
    exact (he _ _ _ (fun j => h (.inl j))).seq (hf _ _ _ (fun j => h (.inr j)))
  | par _ _ h k =>
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := k
    refine ⟨Equiv.sumCongr e f, fun n x y h => ?_⟩
    rw [name_pair, name_pair]
    exact (he _ _ _ (fun j => h (.inl j))).par (hf _ _ _ (fun j => h (.inr j)))
  | ports _ i o h =>
    obtain ⟨e, he⟩ := h
    refine ⟨e, fun n x y h => ?_⟩
    rw [name_wire, name_wire]
    exact (he n x y h).ports i o

def numbering (u : Script G A B) : (tag u).keys ≃ Fin u.events.length :=
  Equiv.ofBijective (slot u le_rfl) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(slot u le_rfl).injective, (tag u).size.trans (Fintype.card_fin _).symm⟩)

theorem SameSites.placed {u : Script G A B} {v : Script H A B} (h : SameSites u v) :
    ∃ e : Fin v.events.length ≃ Fin u.events.length,
      SameSites (place u le_rfl) ((place v le_rfl).index e) := by
  obtain ⟨p, hp⟩ := h.address
  let e := (numbering v).symm.trans (p.symm.trans (numbering u))
  refine ⟨e, ?_⟩
  rw [place, place, Net.index_twice]
  refine hp _ _ _ (fun j => ?_)
  change numbering u j =
    numbering u (p.symm ((numbering v).symm (numbering v (p j))))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
