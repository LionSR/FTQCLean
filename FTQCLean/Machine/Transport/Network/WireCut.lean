/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireForm
import FTQCLean.Machine.Transport.Dephasing.MaskedLayer

/-!
# Wires across a time cut

At a time cut a qubit can contribute a nonzero commutator only if
the **whole** interval between its two neighboring interactions
escapes complete dephasing. This uses both sides of the cut, even with
single-qubit gates and measurements throughout the interval.
-/

open Finset Symp FlatCircuit

namespace AtomArray.Transport.MaskedLayer

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Layers" => List (MaskedLayer A)
local notation "Space" => Submodule F2 (Symp A F2)

/-- No complete dephasing since the last interaction on this site. -/
def intactPast (L : Layers) : A → Prop :=
  L.foldl (fun p B i => B.mask i = 0 ∧ (i ∈ B.gates.interactions ∨ p i)) (fun _ => True)

/-- No complete dephasing up to the next interaction on this site. -/
def intactFuture (R : Layers) : A → Prop :=
  R.foldr (fun B p i => i ∈ B.gates.interactions ∨ B.mask i = 0 ∧ p i) (fun _ => True)

theorem intactPast_snoc (L : Layers) (B : MaskedLayer A) (i : A) :
    intactPast (L ++ [B]) i ↔ B.mask i = 0 ∧ (i ∈ B.gates.interactions ∨ intactPast L i) := by
  rw [intactPast, List.foldl_append]
  rfl

theorem intactFuture_cons (B : MaskedLayer A) (R : Layers) (i : A) :
    intactFuture (B :: R) i ↔ i ∈ B.gates.interactions ∨ B.mask i = 0 ∧ intactFuture R i := Iff.rfl

omit [Fintype A] [DecidableEq A] in
private theorem at_mask {V : Space} {j : A → F2} {i : A} (hi : j i ≠ 0)
    (v w : ↥(dephase j V)) : siteForm i v.val w.val = 0 := by
  rw [siteForm, v.property.2 i hi, w.property.2 i hi, mul_zero, zero_mul, sub_self]

private theorem past_lift (L : Layers) (V : Space) :
    ∃ f : ↥(back L V) → ↥V,
      (∀ v w, form v.val w.val = form (f v).val (f w).val) ∧
      (∀ i, ¬intactPast L i → ∀ v w, siteForm i (f v).val (f w).val = 0) := by
  induction L using List.reverseRecOn generalizing V with
  | nil => exact ⟨fun v => v, fun _ _ => rfl, fun _ hi => (hi trivial).elim⟩
  | append_singleton L B ih =>
    rw [back_append, back_cons, show back [] V = V from rfl]
    obtain ⟨g, hg, hg'⟩ := ih (B.gates.labelsBack (dephase B.mask V))
    obtain ⟨f, hf, hf'⟩ := wire_forms B.gates (dephase B.mask V)
    refine ⟨fun v => ⟨(f (g v)).val, (f (g v)).property.1⟩,
      fun v w => (hg v w).trans (hf _ _), fun i hi v w => ?_⟩
    rw [intactPast_snoc] at hi
    by_cases h : B.mask i = 0
    · have ho : i ∉ B.gates.interactions := fun he => hi ⟨h, Or.inl he⟩
      have hp : ¬intactPast L i := fun he => hi ⟨h, Or.inr he⟩
      exact (hf' i ho (g v) (g w)).symm.trans (hg' i hp v w)
    exact at_mask h _ _

/-- A complete dephasing before the next interaction annihilates the local form. -/
theorem future_zero (R : Layers) (V : Space) (i : A) (hi : ¬intactFuture R i)
    (v w : ↥(back R V)) : siteForm i v.val w.val = 0 := by
  induction R with
  | nil => exact (hi trivial).elim
  | cons B R ih =>
    rw [intactFuture_cons, not_or] at hi
    obtain ⟨f, _, hf⟩ := wire_forms B.gates (dephase B.mask (back R V))
    refine (hf i hi.1 v w).trans ?_
    by_cases h : B.mask i = 0
    · exact ih (fun he => hi.2 ⟨h, he⟩)
        ⟨(f v).val, (f v).property.1⟩ ⟨(f w).val, (f w).property.1⟩
    exact at_mask h (f v) (f w)

open scoped Classical in
/-- Wires crossing the cut after removing all interrupted intervals. -/
noncomputable def intact (L R : Layers) : Finset A :=
  univ.filter fun i => intactPast L i ∧ intactFuture R i

@[simp] theorem mem_intact {L R : Layers} {i : A} :
    i ∈ intact L R ↔ intactPast L i ∧ intactFuture R i := by simp [intact]

/-- **Two-sided quantum cut bound.** Each surviving independent
anticommuting pair needs one uninterrupted wire crossing this cut. -/
theorem pairs_le_intact (L R : Layers) (V : Space) :
    pairCount (back (L ++ R) V) ≤ (intact L R).card := by
  rw [back_append]
  obtain ⟨f, hf, hp⟩ := past_lift L (back R V)
  apply pairCount_le_sites _ (fun v => (f v).val) _ hf
  intro i hi v w
  rw [mem_intact] at hi
  by_cases h : intactPast L i
  · exact future_zero R V i (fun h' => hi ⟨h, h'⟩) (f v) (f w)
  exact hp i h v w

end AtomArray.Transport.MaskedLayer
