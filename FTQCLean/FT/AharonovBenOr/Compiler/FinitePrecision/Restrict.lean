/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Initial

/-!
# A fixed finite subalphabet suffices

Only symbols of the initial cover and their inverses are used.
The proof applies also to infinite generating sets.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ}

theorem rename_seed {l : Table Γ} {h : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ}
    (hc : ∀ a ∈ l.flatten, g a ∈ Set.range h) :
    ∃ t : Table (Fin m), ∀ w ∈ l, ∃ v ∈ t, run h v = run g w := by
  have aux (w : Word Γ) (hw : w ∈ l) : ∃ v, run h v = run g w := by
    have he : IsWord (Set.range h) (w.map g) := by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      exact hc a (List.mem_flatten.mpr ⟨w, hw, ha⟩)
    obtain ⟨v, hv⟩ := named_word he
    exact ⟨v, by rw [run, hv]; rfl⟩
  choose v hv using aux
  refine ⟨l.attach.map fun w => v w.val w.property, fun w hw => ?_⟩
  exact ⟨v w hw, List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩, hv w hw⟩

theorem table_alphabet (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ)
    (hr : IsInvClosed (Set.range g)) (l : Table Γ) :
    ∃ (m : ℕ) (h : Fin m → SU), Set.range h ⊆ Set.range g ∧
      IsInvClosed (Set.range h) ∧ ∀ a ∈ l.flatten, g a ∈ Set.range h := by
  classical
  let t := l.flatten.toFinset.image g
  let s := t ∪ t.image (·⁻¹)
  let e := Fintype.equivFin (↥s)
  let h := fun i => (e.symm i).val
  have hm (u : SU) : u ∈ Set.range h ↔ u ∈ s := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hu
      exact ⟨e ⟨u, hu⟩, by simp [h]⟩
  have ht {u : SU} (hu : u ∈ t) : u ∈ Set.range g := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨a, rfl⟩
  refine ⟨_, h, ?_, ?_, fun a ha => (hm _).mpr (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩))⟩
  · intro u hu
    rcases Finset.mem_union.mp ((hm _).mp hu) with h₁ | h₂
    · exact ht h₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₂
    exact hr _ (ht hv)
  · intro u hu
    apply (hm _).mpr
    rcases Finset.mem_union.mp ((hm _).mp hu) with h₁ | h₂
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, h₁, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₂
    exact Finset.mem_union_left _ (by simpa using hv)

end

end FTQCLean.AharonovBenOr.FinitePrecision
