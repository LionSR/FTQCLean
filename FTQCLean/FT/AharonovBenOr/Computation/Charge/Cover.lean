/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Boundary

/-!
# Combining gate decisions and boundary decisions before any physical draw
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

def cover [DecidableEq J] (e : A ↪ J) (U : Finset J) (g : J → Rule J m w)
    (b : A → Rule J m w) (i : J) : Rule J m w :=
  Function.extend e b (fun j => if j ∈ U then g j else Rule.zero) i

variable [DecidableEq J] {e : A ↪ J} {U : Finset J} {g : J → Rule J m w}
    {b : A → Rule J m w}

theorem cover_at (i : A) : cover e U g b (e i) = b i :=
  e.injective.extend_apply _ _ i

theorem cover_on (h : ∀ i, e i ∉ U) {i : J} (hi : i ∈ U) :
    cover e U g b i = g i := by
  have hn : ¬∃ j, e j = i := fun ⟨j, he⟩ => h j (he.symm ▸ hi)
  simp [cover, Function.extend, hn, hi]

variable [Fintype J]

theorem paid_cover (h : ∀ i, e i ∉ U) (a : Record J m) :
    paid (flags (cover e U g b) a) (gates e) = paid (flags g a) U := by
  rw [paid, ← sum_subset (gates_le h)]
  · exact sum_congr rfl fun i hi => by rw [flags, cover_on h hi]; rfl
  intro i hi hu
  have hn : ¬∃ j, e j = i := fun ⟨j, he⟩ => (gates_iff _ _).mp hi j he
  simp [flags, cover, Function.extend, hn, hu, Rule.zero]

theorem mass_cover (h : ∀ i, e i ∉ U) (F : Finset (J × Fin m)) :
    mass (gates e) (select (cover e U g b) F) =
      2 * paid (flags g (bits F)) U + ∑ i, ((b i).run (bits F)).toNat := by
  rw [mass_eq, selected, paid_cover h]
  simp [flags, cover_at]

omit [DecidableEq J] [Fintype J] in
theorem strikes_mono (a : Record J m) {T : Finset J} (h : U ⊆ T) :
    strikes a U ≤ strikes a T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
