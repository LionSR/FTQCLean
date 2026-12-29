/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# A family of binary linear hashes with a common complement

Use the first `d` bits plus a random linear function of the
remaining `r−d` bits. Each hash together with the unchanged
suffix determines the original word. A distinct pair collides
under at most `2^(-d)` of these hashes. Counting by a free
coordinate keeps this true without any surjectivity estimate.
-/

open Finset Function

namespace F2.SplitHash

variable {ρ D T : Type*} (e : D ⊕ T ≃ ρ)

def tail (x : ρ → F2) : T → F2 := fun j => x (e (.inr j))

theorem tail_add (x y : ρ → F2) : tail e (x + y) = tail e x + tail e y := rfl

variable [Fintype T]

def hash (A : T → D → F2) (x : ρ → F2) : D → F2 :=
  (fun j => x (e (.inl j))) + ∑ t, tail e x t • A t

theorem hash_add (A : T → D → F2) (x y : ρ → F2) :
    hash e A (x + y) = hash e A x + hash e A y := by
  unfold hash
  rw [tail_add, add_add_add_comm (fun j => x (e (.inl j)))]
  simp only [Pi.add_apply, add_smul, sum_add_distrib]
  rfl

theorem joint {A : T → D → F2} {x y : ρ → F2}
    (hh : hash e A x = hash e A y) (ht : tail e x = tail e y) : x = y := by
  unfold hash at hh
  rw [ht] at hh
  have he := add_right_cancel hh
  funext i
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · exact congrFun he j
  exact congrFun ht j

variable [DecidableEq T]

theorem update {x : ρ → F2} {i : T} (hi : tail e x i = 1)
    (A : T → D → F2) (v : D → F2) :
    hash e (A + Pi.single i v) x = hash e A x + v := by
  simp only [hash, Pi.add_apply, Pi.single_apply, smul_add, smul_ite, smul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hi, one_smul, add_assoc]

variable [Fintype D] [DecidableEq D]

theorem collision {x y : ρ → F2} (hne : x ≠ y) :
    Fintype.card (D → F2) * #(univ.filter fun A => hash e A x = hash e A y) ≤
      Fintype.card (T → D → F2) := by
  let C := univ.filter fun A => hash e A x = hash e A y
  rcases C.eq_empty_or_nonempty with he | he
  · change Fintype.card (D → F2) * #C ≤ _
    simp [he]
  obtain ⟨A, hA⟩ := he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp
    (show tail e x ≠ tail e y from fun h => hne (joint e (mem_filter.mp hA).2 h))
  have hp : tail e (x + y) i = 1 := by
    rw [tail_add, Pi.add_apply]
    exact (F2.eq_zero_or_eq_one _).resolve_left fun h =>
      hi ((add_eq_zero_iff_eq_neg.mp h).trans (F2.neg_eq _))
  let f (a : (D → F2) × C) : T → D → F2 := a.2.val + Pi.single i a.1
  have recover (a : (D → F2) × C) : hash e (f a) (x + y) = a.1 := by
    unfold f
    rw [update _ hp, hash_add,
      (mem_filter.mp a.2.property).2, F2.vec_add_self, zero_add]
  have hf : Injective f := by
    rintro ⟨u, B⟩ ⟨v, C⟩ he
    have hu : u = v := (recover (u, B)).symm.trans
      ((congrArg (fun A => hash e A (x + y)) he).trans (recover (v, C)))
    subst v
    exact Prod.ext rfl (Subtype.ext (add_right_cancel he))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf

end F2.SplitHash
