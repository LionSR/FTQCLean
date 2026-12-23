/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Kernels
import FTQCLean.FT.AharonovBenOr.Network.Response.Masked

/-!
# Reconstructing the physical channel of one tick from its records
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def factor (h : Bool) (d : Hardware G J) (a b x y : Tip G J E → Q)
    (r : Node G J E) : ℂ :=
  let s := r.2.2.1
  let o : G.output s → Tip G J E := fun j => .inr (r.2.1, ⟨s, j⟩)
  component (if h then d.replace r.2.1 s else G.gate s)
    (a ∘ r.2.2.2) (b ∘ r.2.2.2) (x ∘ o) (y ∘ o)

theorem component_product (u : Net G J A B) (ht : u.ticks = 1)
    (h : Bool) (d : Hardware G J) (t : ℕ) (z : A → Tip G J E)
    (a b x y : Tip G J E → Q) :
    component (u.run (fun _ => h) d) (a ∘ z) (b ∘ z)
      (x ∘ (diagram u t z).1) (y ∘ (diagram u t z).1) =
      ((diagram u t z).2.map (factor h d a b x y)).prod := by
  induction u with
  | gate =>
    rw [diagram, Multiset.map_singleton, Multiset.prod_singleton]
    rfl
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [Net.ticks] at ht
    omega
  | both u v hu hv =>
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    rw [Net.ticks] at ht
    rw [Net.run, component_tensor, diagram, Multiset.map_add, Multiset.prod_add]
    exact congrArg₂ (· * ·) (hu (by omega) fun i => z (.inl i))
      (hv (by omega) fun i => z (.inr i))
  | wires u i o hu =>
    have swap (f : Tip G J E → Q) :
        move Q o (f ∘ (diagram (u.wires i o) t z).1) =
          f ∘ (diagram u t (z ∘ i.symm)).1 := by
      funext j
      simp only [move, diagram, Function.comp_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      rfl
    rw [Net.run, component_move, swap x, swap y]
    exact hu ht (z ∘ i.symm)

theorem move_assign {P : Type} (a : P → Q) (z : A → P) (w : B → P) (i : A ≃ B)
    (h : ∀ j, z j = w (i j)) :
    move Q i (a ∘ z) = a ∘ w := by
  funext j
  change a (z (i.symm j)) = a (w j)
  rw [h, Equiv.apply_symm_apply]

theorem tick_channel [Nonempty Q] {u : Net G J A B} {v : Net G J C D}
    (hu : u.ticks = 1) (hv : v.ticks = 1) (h : Bool) (d : Hardware G J)
    {z : A → Tip G J E} {w : C → Tip G J E} {i : A ≃ C} {o : B ≃ D}
    (hi : Function.Injective z) (ho : Function.Injective (diagram u t z).1)
    (hin : ∀ j, z j = w (i j))
    (hout : ∀ j, (diagram u t z).1 j = (diagram v t w).1 (o j))
    (he : (diagram u t z).2 = (diagram v t w).2) :
    SameChannel (u.run (fun _ => h) d) (v.run (fun _ => h) d) i o := by
  refine SameChannel.of_components (fun a b x y => ?_)
  have aux {P : Ports} {q : P → Tip G J E} (hq : Function.Injective q) (r : Wire P Q) :
      ∃ c : Tip G J E → Q, r = c ∘ q := by
    let l := Classical.arbitrary Q
    exact ⟨Function.extend q r (fun _ => l), (Function.extend_comp hq _ _).symm⟩
  obtain ⟨a, rfl⟩ := aux hi a
  obtain ⟨b, rfl⟩ := aux hi b
  obtain ⟨x, rfl⟩ := aux ho x
  obtain ⟨y, rfl⟩ := aux ho y
  rw [move_assign a z w i hin, move_assign b z w i hin,
    move_assign x _ _ o hout, move_assign y _ _ o hout,
    component_product u hu h d t z, component_product v hv h d t w, he]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
