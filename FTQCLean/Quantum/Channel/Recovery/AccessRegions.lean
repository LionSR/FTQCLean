/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessOverlap
import FTQCLean.Quantum.Register.Basic

/-!
# Overlapping registers

A pair of sets of lost sites divides a register into four regions.
The shared output configuration is the register on the complement
of their union. The construction allows different local dimensions.
-/

namespace Capacity.Access

noncomputable section

variable {ι : Type} (X : ι → Type)

/-- Configurations of the sites satisfying a predicate. -/
abbrev Part (P : ι → Prop) := ∀ i : {i // P i}, X i

open Classical in
private def glue {P Q R : ι → Prop} (h : ∀ i, R i ↔ P i ∨ Q i)
    (hd : ∀ i, P i → ¬ Q i) : Part X P × Part X Q ≃ Part X R where
  toFun x i :=
    if hp : P i then x.1 ⟨i,hp⟩ else x.2 ⟨i,((h i).mp i.property).resolve_left hp⟩
  invFun v := (fun i => v ⟨i,(h i).mpr (.inl i.property)⟩,
    fun i => v ⟨i,(h i).mpr (.inr i.property)⟩)
  left_inv v := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [show ¬ P i from fun hi => hd _ hi i.property]
  right_inv v := by
    funext i
    dsimp only
    split <;> rfl

private theorem glue_left {P Q R : ι → Prop} {h : ∀ i, R i ↔ P i ∨ Q i}
    {hd : ∀ i, P i → ¬ Q i} {x : Part X P} {y : Part X Q} {i : ι}
    {hi : R i} (hp : P i) : glue X h hd (x,y) ⟨i,hi⟩ = x ⟨i,hp⟩ := by
  simp [glue,hp]

private theorem glue_right {P Q R : ι → Prop} {h : ∀ i, R i ↔ P i ∨ Q i}
    {hd : ∀ i, P i → ¬ Q i} {x : Part X P} {y : Part X Q} {i : ι}
    {hi : R i} (hq : Q i) : glue X h hd (x,y) ⟨i,hi⟩ = y ⟨i,hq⟩ := by
  simp [glue,show ¬ P i from fun hp => hd _ hp hq]

variable [DecidableEq ι]

/-- Reassemble the same physical configuration for the two decoders. -/
def cutRegions (L R : Finset ι) :
    Regions (Register.cut X L) (Register.cut X R)
      (Part X (fun i => i ∈ L ∧ i ∉ R)) (Part X (fun i => i ∉ L ∧ i ∈ R))
      (Part X (fun i => i ∉ L ∧ i ∉ R)) (Part X (fun i => i ∈ L ∧ i ∈ R)) where
  lostLeft := glue X (by intro i; tauto) (by intro i; tauto)
  lostRight := glue X (by intro i; tauto) (by intro i; tauto)
  seenLeft := glue X (by intro i; tauto) (by intro i; tauto)
  seenRight := glue X (by intro i; tauto) (by intro i; tauto)
  agree y u w v := by
    apply Prod.ext
    · funext i
      obtain ⟨i,hi⟩ := i
      simp only [Register.cut_apply_fst]
      by_cases h : i ∈ L
      · rw [Register.cut_symm_apply_of_mem _ _ h,glue_left _ ⟨h,hi⟩,glue_left _ ⟨h,hi⟩]
      · rw [Register.cut_symm_apply_of_notMem _ _ h,glue_right _ ⟨h,hi⟩,glue_right _ ⟨h,hi⟩]
    · funext i
      obtain ⟨i,hi⟩ := i
      simp only [Register.cut_apply_snd]
      by_cases h : i ∈ L
      · rw [Register.cut_symm_apply_of_mem _ _ h,glue_right _ ⟨h,hi⟩,glue_right _ ⟨h,hi⟩]
      · rw [Register.cut_symm_apply_of_notMem _ _ h,glue_left _ ⟨h,hi⟩,glue_left _ ⟨h,hi⟩]

end

end Capacity.Access
