/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.KindCover

/-!
# Domination for random sets

The events of a random set `B` of slots, such as the set of the slots that hold bad magic states,
are dominated by the events `W ⊆ B` with the weights `∏ a ∈ W, p a` of local stochastic noise
(`WeightedCover.SetCov`). The rules are those of `WeightedCover.Dom`; events of disjoint sets of
slots have the product of the weights.

## Main definitions

* `WeightedCover.SetCov p E v`: the event `E` of a random set is dominated with the weight `v`.
* `WeightedCover.pull g B`: the part of a set on the image of `g`.

## Main statements

* `WeightedCover.SetCov.forall_mem`: events of disjoint families of slots.
* `WeightedCover.SetCov.and`: events of two disjoint sets of slots.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1.
-/

open Finset
open scoped ENNReal

namespace WeightedCover

/-- **Domination of an event of a random set** by the events `W ⊆ B`, with the product of the rates
`p`. -/
def SetCov {α : Type*} (p : α → ℝ≥0∞) (E : Finset α → Prop) (v : ℝ≥0∞) : Prop :=
  Dom (Sites fun a => {B : Finset α | a ∈ B}) (fun W => ∏ a ∈ W, p a) {B | E B} v

/-- The part of a set on the image of `g`. -/
def pull {α β : Type*} [Fintype β] [DecidableEq α] (g : β → α) (B : Finset α) : Finset β :=
  univ.filter fun b => g b ∈ B

theorem mem_pull {α β : Type*} [Fintype β] [DecidableEq α] {g : β → α} {B : Finset α} {b : β} :
    b ∈ pull g B ↔ g b ∈ B := by simp [pull]

namespace SetCov

variable {α : Type*} {p : α → ℝ≥0∞} {E E' : Finset α → Prop} {v v' : ℝ≥0∞}

theorem mono (h : SetCov p E v) (hE : ∀ B, E' B → E B) (hv : v ≤ v') : SetCov p E' v' :=
  Dom.mono h hE hv

theorem one : SetCov p E 1 := by
  have := Dom.base (B := Sites fun a => {B : Finset α | a ∈ B}) (w := fun W => ∏ a ∈ W, p a) ∅
  exact this.mono (fun _ _ s hs => absurd hs (notMem_empty s)) (by simp)

theorem false : SetCov p (fun _ => False) v := Dom.empty.mono (fun _ h => h) le_rfl

theorem or (h : SetCov p E v) (h' : SetCov p E' v') : SetCov p (fun B => E B ∨ E' B) (v + v') :=
  Dom.union h h'

/-- A slot is in the set. -/
theorem mem (a : α) : SetCov p (fun B => a ∈ B) (p a) :=
  (Dom.base (B := Sites fun a => {B : Finset α | a ∈ B}) (w := fun W => ∏ a ∈ W, p a) {a}).mono
    (fun B (hB : a ∈ B) s hs => by rwa [mem_singleton.mp hs]) (by simp)

/-- The union bound over the slots of a type. -/
theorem nonempty [Fintype α] : SetCov p (fun B => B.Nonempty) (∑ a, p a) :=
  (Dom.iUnion fun a => mem (p := p) a).mono (fun B ⟨a, ha⟩ => by simpa using ⟨a, ha⟩) le_rfl

/-- An event that forces a set of one of the lists of sets. -/
theorem of_list {τ : Type*} (l : List τ) (W : τ → Finset α)
    (h : ∀ B, E B → ∃ t ∈ l, W t ⊆ B) : SetCov p E (l.map fun t => ∏ a ∈ W t, p a).sum :=
  Dom.list l (F := fun t => {B | W t ⊆ B}) (fun t _ => Dom.base (B := Sites fun a =>
    {B : Finset α | a ∈ B}) (w := fun W => ∏ a ∈ W, p a) (W t)) h

/-- **An event of an image**: the image contains a set at most with the product of the rates
`q`. -/
theorem comap {β : Type*} {q : β → ℝ≥0∞} {E : Finset β → Prop} (f : Finset α → Finset β)
    (h : ∀ W, SetCov p (fun B => W ⊆ f B) (∏ b ∈ W, q b)) (hE : SetCov q E v) :
    SetCov p (fun B => E (f B)) v :=
  Dom.comap' f h hE

section Families

variable [DecidableEq α]

/-- **Events of disjoint families of slots** have the product of the weights. -/
theorem forall_mem {ι : Type*} [Finite ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (g : ∀ i, β i → α) (hg : ∀ i, Function.Injective (g i))
    (hd : ∀ i j a b, g i a = g j b → i = j) {E : ∀ i, Finset (β i) → Prop} {v : ι → ℝ≥0∞}
    (h : ∀ i, SetCov (p ∘ g i) (E i) (v i)) (S : Finset ι) :
    SetCov p (fun B => ∀ i ∈ S, E i (pull (g i) B)) (∏ i ∈ S, v i) := by
  classical
  have := Fintype.ofFinite ι
  have h1 := Dom.iInter_sites (Ω' := fun i => Finset (β i)) (σ' := β)
    (on := fun a => {B : Finset α | a ∈ B}) (on' := fun i b => {B : Finset (β i) | b ∈ B})
    (q := p) (q' := fun i => p ∘ g i) (fun i B => pull (g i) B) g hg hd
    (fun i b B hb => mem_pull.mp hb) (fun _ _ => rfl)
    (E := fun i => {B | i ∈ S → E i B}) (v := fun i => if i ∈ S then v i else 1) fun i => by
      by_cases hi : i ∈ S
      · exact (h i).mono (fun B hB => hB hi) (by rw [ite_eq_left hi])
      · rw [ite_eq_right hi]
        exact SetCov.one (E := fun B => i ∈ S → E i B)
  rw [Finset.prod_ite_mem, univ_inter] at h1
  exact h1

/-- Domination of the events of the slots on the image of an injection. -/
theorem dom_pull {β : Type*} [Fintype β] {g : β → α} {E : Finset β → Prop}
    (h : SetCov (p ∘ g) E v) :
    Dom (fun W : Finset β => {B : Finset α | W ⊆ pull g B}) (fun W => ∏ b ∈ W, p (g b))
      {B | E (pull g B)} v :=
  Dom.comap' (B := fun W : Finset β => {B : Finset α | W ⊆ pull g B})
    (w := fun W => ∏ b ∈ W, p (g b)) (pull g)
    (fun W => Dom.base (B := fun W : Finset β => {B : Finset α | W ⊆ pull g B}) W) h

/-- **Events of two disjoint sets of slots** have the product of the weights. -/
theorem and {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂] {g₁ : β₁ → α} {g₂ : β₂ → α}
    (h₁ : Function.Injective g₁) (h₂ : Function.Injective g₂) (hd : ∀ a b, g₁ a ≠ g₂ b)
    {E₁ : Finset β₁ → Prop} {E₂ : Finset β₂ → Prop} (hE₁ : SetCov (p ∘ g₁) E₁ v)
    (hE₂ : SetCov (p ∘ g₂) E₂ v') :
    SetCov p (fun B => E₁ (pull g₁ B) ∧ E₂ (pull g₂ B)) (v * v') := by
  refine Dom.mono (Dom.trans (fun W => ?_) (Dom.inter hE₁.dom_pull hE₂.dom_pull))
    (fun B hB => hB) le_rfl
  have hdis : Disjoint (W.1.map ⟨g₁, h₁⟩) (W.2.map ⟨g₂, h₂⟩) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    obtain ⟨b, -, hb⟩ := mem_map.mp hy
    exact hd a b hb.symm
  refine (Dom.base (W.1.map ⟨g₁, h₁⟩ ∪ W.2.map ⟨g₂, h₂⟩)).mono (fun B hB s hs => ?_)
    (le_of_eq ?_)
  · rcases mem_union.mp hs with hs | hs
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hs
      exact mem_pull.mp (hB.1 ha)
    · obtain ⟨a, ha, rfl⟩ := mem_map.mp hs
      exact mem_pull.mp (hB.2 ha)
  · rw [prod_union hdis, prod_map, prod_map]
    rfl

/-- An event of the sets of slots on the image of one injection. -/
theorem comp_pull {β : Type*} [Fintype β] {g : β → α} (hg : Function.Injective g)
    {E : Finset β → Prop} (h : SetCov (p ∘ g) E v) : SetCov p (fun B => E (pull g B)) v := by
  have h1 := forall_mem (ι := Unit) (fun _ => g) (fun _ => hg) (fun _ _ _ _ _ => rfl)
    (E := fun _ => E) (v := fun _ => v) (fun _ => h) univ
  exact h1.mono (fun B hB _ _ => hB) (by simp)

end Families

end SetCov

end WeightedCover
