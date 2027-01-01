/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleHoles
import FTQCLean.Stabilizer.CheckCost.Incidence.SupportVolume
import FTQCLean.Symplectic.SupportSeparation

/-!
# The last spare syndrome

An injective syndrome assignment to all Pauli labels on a family
of supports including the empty support cannot leave exactly one
address unused. This new observation applies beyond full Hamming
balls. It does not require commutation of the check rows.
-/

open Finset Function F2.WeightFloor

namespace Symp

variable {ι : Type*}

/-- Cycle the three nonzero Pauli labels at every site. -/
def cycleBits (v : Symp ι F2) : Symp ι F2 := mk v.z (v.x + v.z)

theorem cycleBits_three (v : Symp ι F2) : cycleBits (cycleBits (cycleBits v)) = v := by
  funext i
  rcases i with i | i <;>
    rcases F2.eq_zero_or_eq_one (v (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (v (.inr i)) with hz | hz <;>
    simp [cycleBits, hx, hz, F2.add_self]

variable [Fintype ι]

theorem support_cycleBits (v : Symp ι F2) : (cycleBits v).support = v.support := by
  ext i
  rcases F2.eq_zero_or_eq_one (v (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (v (.inr i)) with hz | hz <;>
    simp [cycleBits, hx, hz, F2.add_self]

variable [DecidableEq ι] {G : Finset (Finset ι)}

/-- The sum of all labels on any family of supports is zero. -/
theorem sum_support_labels (G : Finset (Finset ι)) :
    ∑ v : Symp ι F2 with v.support ∈ G, v = 0 := by
  let A := univ.filter (fun v : Symp ι F2 => v.support ∈ G)
  have he : ∑ v ∈ A, cycleBits v = ∑ v ∈ A, v :=
    sum_bij' (fun v _ => cycleBits v) (fun v _ => cycleBits (cycleBits v))
      (by simp [A, support_cycleBits]) (by simp [A, support_cycleBits])
      (fun v _ => cycleBits_three v) (fun v _ => cycleBits_three v) (fun _ _ => rfl)
  have hx := congrArg x he
  have hz := congrArg z he
  simp only [map_sum, cycleBits, x_mk, z_mk, sum_add_distrib] at hx hz
  have h₁ : ∑ v ∈ A, v.x = 0 := add_right_cancel (hz.trans (zero_add _).symm)
  have h₂ := hx.trans h₁
  change ∑ v ∈ A, v = 0
  funext i
  rcases i with i | i
  · change x (∑ v ∈ A, v) i = 0
    rw [map_sum, h₁]
    rfl
  change z (∑ v ∈ A, v) i = 0
  rw [map_sum, h₂]
  rfl

namespace Checks

variable {κ : Type*} [Fintype κ] {g : κ → Symp ι F2}

omit [DecidableEq ι] in
/-- Orthogonality of the full binary cube rules out the last
missing address when the assigned labels include zero. -/
theorem no_one_hole (hr : 3 ≤ Fintype.card κ) (h₀ : ∅ ∈ G)
    (h : SeparatesLabels (Submodule.span F2 (Set.range g)) G) :
    labelCount G + 1 ≠ 2 ^ Fintype.card κ := by
  classical
  let A := univ.filter (fun v : Symp ι F2 => v.support ∈ G)
  let D := A.image (readout g)
  have hi : Set.InjOn (readout g) A := by
    intro v hv w hw he
    apply h _ (mem_filter.mp hv).2 _ (mem_filter.mp hw).2
    rw [mem_dual_iff, map_sub, he, sub_self]
  have ht : #D = labelCount G := by rw [labelCount_eq]; exact card_image_of_injOn hi
  have hz : 0 ∈ D := mem_image.mpr ⟨0, by simp [A, h₀], map_zero _⟩
  have hs : ∑ u ∈ D, u = 0 := by
    rw [show D = A.image (readout g) from rfl, sum_image hi, ← map_sum]
    rw [show ∑ v ∈ A, v = 0 from sum_support_labels G, map_zero]
  have hu : GramZero (univ : Finset (κ → F2)) := by
    simpa using (show GramZero (∅ : Finset (κ → F2)) by intro i j; simp).complement hr
  intro hc
  have hd := card_add_card_compl D
  rw [Fintype.card_fun, ZMod.card] at hd
  obtain ⟨u, he⟩ := card_eq_one.mp (show #Dᶜ = 1 by omega)
  have hh := sum_compl_add_sum D (fun x => x)
  rw [he, sum_singleton, hs, add_zero, hu.total] at hh
  exact mem_compl.mp (show u ∈ Dᶜ by simp [he]) (hh.symm ▸ hz)

end Checks
end Symp
