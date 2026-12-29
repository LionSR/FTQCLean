/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.DiagonalTriples
import FTQCLean.Binary.TricolorProducts

/-!
# Products of matchings and dense lists of additive triangles

An even number of binary coordinates permits a complete mapping:
all three lists can simultaneously be permutations. Taking the
product with a tri-colored matching then limits mixed triangles
to fibers of the matching label.
-/

open Function

namespace F2

variable {A B ρ σ : Type*} {x y z : A → ρ → F2} {x' y' z' : B → σ → F2}

theorem Tricolor.triangles (h : Tricolor x y z) : Triangles x y z :=
  ⟨h.add, h.left_injective, h.right_injective, h.sum_injective⟩

namespace Triangles

open Tricolor

theorem restrict (h : Triangles x y z) {e : B → A} (he : Injective e) :
    Triangles (x ∘ e) (y ∘ e) (z ∘ e) :=
  ⟨fun i => h.add (e i), h.left.comp he, h.right.comp he, h.output.comp he⟩

private theorem inj (h : Injective x) (h' : Injective x') : Injective (pair x x') := by
  intro p q he
  exact Prod.ext (h (funext fun i => congrFun he (.inl i)))
    (h' (funext fun j => congrFun he (.inr j)))

theorem prod (h : Triangles x y z) (h' : Triangles x' y' z') :
    Triangles (pair x x') (pair y y') (pair z z') := by
  refine ⟨?_, inj h.left h'.left, inj h.right h'.right, inj h.output h'.output⟩
  intro p
  funext i
  exact Sum.rec (fun i => congrFun (h.add p.1) i) (fun j => congrFun (h'.add p.2) j) i

private def x2 (u : F2 × F2) : Bool → F2
  | false => u.1
  | true => u.2

private def y2 (u : F2 × F2) : Bool → F2
  | false => u.2
  | true => u.1 + u.2

private theorem full_two : Triangles x2 y2 (x2 + y2) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · change ∀ u v, x2 u = x2 v → u = v
    decide +kernel
  · change ∀ u v, y2 u = y2 v → u = v
    decide +kernel
  change ∀ u v, (x2 + y2) u = (x2 + y2) v → u = v
  decide +kernel

/-- A dense list of `4^(s+1)` triangles in `2(s+1)` coordinates,
paired for a subsequent orthogonality construction. -/
theorem paired (s : ℕ) :
    ∃ x y z : Fin (2 * 4 ^ s) × Bool → Fin (s + 1) × Bool → F2, Triangles x y z := by
  let e : Fin (2 * 4 ^ s) × Bool ≃ (Fin (s + 1) → F2 × F2) :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        F2, ZMod.card]
      rw [show 2 * 2 = 4 by decide, pow_succ]
      ring)
  exact ⟨_, _, _, (full_two.power (Fin (s + 1))).restrict e.injective⟩

end Triangles

end F2
