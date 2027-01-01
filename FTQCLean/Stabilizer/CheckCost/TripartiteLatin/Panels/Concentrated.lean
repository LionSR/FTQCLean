/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Residual
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Combine

/-!
# A panel serving the bulk and the remainder together

The same high-load site now supports both the edge lists
needed by the main board and `4lz` extra logical qubits.
This shares the panel charge between the two purposes.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Shifts

open Split

variable {l a z m c : ℕ} [NeZero l]
  (e : Fin z ⊕ Fin m ≃ Fin l) (k : Fin z ⊕ Fin c ≃ Fin a)

theorem tally (f : V l a → V l a → F2) :
    total (panel l a) f =
      (∑ b, ∑ w, f ((remaining e k).x b w) ((remaining e k).y b w)) +
      ∑ r, corners (triangle e k r) f := by
  let g (p : Bool × ListSide l a) := f (edge l a p).1 (edge l a p).2
  have hh := Equiv.sum_comp (Equiv.ofBijective _ (bijective e k)) g
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type g] at hh
  rw [Split.tally]
  refine hh.symm.trans ?_
  apply congrArg (_ + ·)
  simp only [Equiv.ofBijective_apply, g, triangle_edge, corners]

def layout (hl : 2 ≤ l) : Layout (remaining e k) Unit (Tri l z) where
  blocks := Split.block hl a
  extra := triangle e k
  two r i := by
    rw [← triangle_edge]
    exact ends_size ((pairs l a).apart _ _)
  simple := by
    rintro ⟨r, i⟩ ⟨t, j⟩ he
    simp only [← triangle_edge] at he
    exact Sum.inr.inj (ends_inj e k (a₁ := .inr (r, i)) (a₂ := .inr (t, j)) he)
  apart := by
    intro r i b w he
    rw [← triangle_edge] at he
    have hh := ends_inj e k (a₁ := .inr (r, i)) (a₂ := .inl (b, w)) he
    cases hh
  tally f := by
    rw [Fintype.sum_unique]
    exact tally e k f

end Shifts

/-- A single panel in which `z` pairs of centers participate
in internal triangles, with the other `c` pairs reserved for
edge positions. The parameter `m` counts unused shifts. -/
theorem Component.bulk {z m c l : ℕ} (hl : 2 ≤ l) (he : z + m = l) :
    Component (2 * (z + c) + 1) (2 * l) (2 * l * (m + 2 * c + 1))
      1 (4 * l * z) (4 * l + 2 * (z + c) + 1) := by
  let : NeZero l := ⟨by omega⟩
  let e : Fin z ⊕ Fin m ≃ Fin l := Fintype.equivOfCardEq (by simp [he])
  let k : Fin z ⊕ Fin c ≃ Fin (z + c) := Fintype.equivOfCardEq (by simp)
  refine ⟨Split.Odd (z + c), Split.Even l, Shifts.Rest l m c, Unit, Shifts.Tri l z,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, Shifts.layout e k hl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [Split.Odd, Split.Even]
  · simp [Split.Even]
  · simp only [Shifts.Rest, Split.Even, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    ring
  · simp only [Shifts.Tri, Split.Even, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  exact (Split.price (a := z + c) hl).le

end Symp.Checks.TripartiteLatin
