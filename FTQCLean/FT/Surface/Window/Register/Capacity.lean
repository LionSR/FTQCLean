/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Machine

/-!
# Size of the state passed between local fits

A queue of b+2 words, the first report, the carry and the two
accumulators suffice. This counts the state of one check family,
excluding the workspace or time used by the minimum-weight solver.
The bounds on its row and column sets hold at every step.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Checks

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (known : Bool) (b : ℕ)

open Detector (Queue slice slide stream rows changes band)

theorem edge_size (i : ℕ) :
    Fintype.card ((band A.H known (Fintype.card P)).Edge i) ≤ Fintype.card Q := by
  refine Fintype.card_le_of_injective (fun j => j.val.2) ?_
  intro j l e
  exact Subtype.ext (Prod.ext (Fin.ext (j.property.trans l.property.symm)) e)

theorem stored [DecidableEq P] (i : ℕ) :
    Fintype.card (A.Store known b i) ≤ 2 ^ ((b + 6) * Fintype.card P) := by
  simp only [Store, Queue, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [A.count, A.edge_size known i, Nat.mul_le_mul_left b A.count]

theorem rows_size (i : ℕ) :
    Fintype.card ((band A.H known (Fintype.card P)).Rows i b) ≤
      (b + 1) * Fintype.card P := by
  let S := band A.H known (Fintype.card P)
  let e : S.Rows i b → Fin (b + 1) × Q := fun j =>
    (⟨S.row j.val - i, by have := j.property.2; omega⟩, j.val.2)
  have inj : Function.Injective e := by
    intro j l h
    have t := congrArg Fin.val (Prod.mk.inj h).1
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Prod.mk.inj h).2)
    change S.row j.val = S.row l.val
    have := j.property.1
    have := l.property.1
    simp only at t
    omega
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ A.count

def letter (v : Site P Q) : P ⊕ Q :=
  match v with
  | .inl (_, p) => .inl p
  | .inr (_, q) => .inr q

omit [Fintype Q] [DecidableEq Q] in
theorem identify {v w : Site P Q} (ht : Window.time v = Window.time w)
    (hx : letter v = letter w) : v = w := by
  rcases v with ⟨i, p⟩|⟨i, q⟩ <;> rcases w with ⟨j, a⟩|⟨j, c⟩ <;>
    simp only [letter, Window.time, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at hx ht ⊢
  all_goals exact ⟨Fin.ext ht, hx⟩

theorem sites_size (i : ℕ) :
    Fintype.card ((band A.H known (Fintype.card P)).Sites i b) ≤
      (b + 1) * (2 * Fintype.card P) := by
  let S := band A.H known (Fintype.card P)
  let e : S.Sites i b → Fin (b + 1) × (P ⊕ Q) := fun j =>
    (⟨S.time j.val - i, by have := j.property.2; omega⟩, letter j.val)
  have inj : Function.Injective e := by
    intro j l h
    have t := congrArg Fin.val (Prod.mk.inj h).1
    refine Subtype.ext (identify ?_ (Prod.mk.inj h).2)
    change S.time j.val = S.time l.val
    have := j.property.1
    have := l.property.1
    simp only at t
    omega
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left A.count _)

end Checks

end LatticeSurgery.Seam.Parallel.Initialization
