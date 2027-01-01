/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.SumFreeBound

/-!
# Disjoint triangles and all their mixed sums

The data for the binary case of Fox and Lovász,
*A tight bound for Green's arithmetic triangle removal lemma
in vector spaces* (arXiv:1606.01230), Theorem 3. Each of the
three lists is injective, and the diagonal is present. Mixed
triangles are allowed. Both the list length and the number of
triangles multiply under direct powers.
-/

open Function Finset

namespace F2

variable {I ρ : Type*}

/-- A family of disjoint additive triangles, one in each row.
The parts are distinguished even when two values coincide. -/
structure Triangles (x y z : I → ρ → F2) : Prop where
  add : ∀ i, x i + y i = z i
  left : Injective x
  right : Injective y
  output : Injective z

namespace Triangles

abbrev Edge (I : Type*) := I × I × I

variable {x y z : I → ρ → F2}

/-- Cartesian power of a list, with the power index as the
outermost coordinate. -/
def repeatList (x : I → ρ → F2) (D : Type*) (i : D → I) (a : D × ρ) := x (i a.1) a.2

private theorem power_inj (h : Injective x) (D : Type*) : Injective (repeatList x D) := by
  intro i j he
  exact funext fun d => h (funext fun a => congrFun he (d, a))

theorem power (h : Triangles x y z) (D : Type*) :
    Triangles (repeatList x D) (repeatList y D) (repeatList z D) :=
  ⟨fun i => funext fun a => congrFun (h.add (i a.1)) a.2,
    power_inj h.left D, power_inj h.right D, power_inj h.output D⟩

variable [Fintype ρ]

/-- Mixed triples with all three indices in the selected set. -/
def edges (x y z : I → ρ → F2) (S : Finset I) : Finset (Edge I) :=
  (S ×ˢ S ×ˢ S).filter fun e => x e.1 + y e.2.1 = z e.2.2

variable {S : Finset I}

theorem mem {e : Edge I} :
    e ∈ edges x y z S ↔ e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S ∧
      x e.1 + y e.2.1 = z e.2.2 := by simp [edges, and_assoc]

theorem card_le (h : Triangles x y z) (S : Finset I) : #S ≤ #(edges x y z S) := by
  apply card_le_card_of_injOn (fun i => (i, i, i))
  · exact fun i hi => mem.mpr ⟨hi, hi, hi, h.add _⟩
  intro i _ j _ he
  exact congrArg Prod.fst he

theorem card_upper (h : Triangles x y z) (S : Finset I) :
    #(edges x y z S) ≤ #S ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun e => (e.1, e.2.1))
  · exact fun e he => mem_product.mpr ⟨(mem.mp he).1, (mem.mp he).2.1⟩
  intro e he f hf heq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
  exact Prod.ext h₁ (Prod.ext h₂ (h.output (by
    rw [← (mem.mp he).2.2.2, ← (mem.mp hf).2.2.2, h₁, h₂])))

theorem edges_erase [DecidableEq I] (x y z : I → ρ → F2) (S : Finset I) (i : I) :
    edges x y z (S.erase i) = (edges x y z S).filter
      (fun e => ¬(i = e.1 ∨ i = e.2.1 ∨ i = e.2.2)) := by
  ext e
  simp only [mem_filter, mem, mem_erase]
  grind

variable [Fintype I]

/-- Total number of additive triples, including the diagonal. -/
def count (x y z : I → ρ → F2) := #(edges x y z univ)

theorem count_power (x y z : I → ρ → F2) (D : Type*) [Fintype D] [DecidableEq D] :
    count (repeatList x D) (repeatList y D) (repeatList z D) =
      count x y z ^ Fintype.card D := by
  let E := edges x y z univ
  let F := edges (repeatList x D) (repeatList y D) (repeatList z D) univ
  have he (e : Edge (D → I)) : e ∈ F ↔
      ∀ d, (e.1 d, e.2.1 d, e.2.2 d) ∈ E := by
    simp only [F, E, mem, mem_univ, true_and, funext_iff]
    exact ⟨fun h d a => h (d, a), fun h p => h p.1 p.2⟩
  let p : F ≃ (D → E) := {
    toFun := fun e d => ⟨_, (he _).mp e.property d⟩
    invFun := fun f => ⟨(fun d => (f d).val.1, fun d => (f d).val.2.1,
      fun d => (f d).val.2.2), (he _).mpr (fun d => (f d).property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa only [count, F, E, Fintype.card_fun, Fintype.card_coe] using Fintype.card_congr p

end Triangles

end F2
