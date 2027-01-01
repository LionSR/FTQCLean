/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Space
import FTQCLean.FT.Surface.Trellis.Scan.Strips

/-!
# Storage for both shapes of a growth stage

Each check family of a rectangular strip fits in the area
of its bounding square. A level can be charged at the same
distance as its output.
-/

open Finset Matrix
open HGP.OpenPatch (Qubit)

namespace SurfaceComputation.Frontier

open LatticeSurgery.Seam.Parallel.Register.Factory.Relay
open SurfaceGrowth CodeGrowth

theorem monotone_budget : Monotone budget := by
  intro a b h
  unfold budget
  gcongr

theorem volume {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}
    (u : Fintype.card P ≤ 5 * (T + 2) ^ 2) (v : Fintype.card Q ≤ 3 * (T + 2) ^ 2) :
    Fintype.card (FrameDem.Fault P Q T) ≤ 12 * (T + 2) ^ 3 := by
  simp only [FrameDem.Fault, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  refine (Nat.add_le_add (Nat.mul_le_mul_left (T + 2) u)
    (Nat.mul_le_mul (show T + 1 ≤ T + 2 by omega) v)).trans ?_
  ring_nf
  omega

theorem rectangle {T b : ℕ} (h : b ≤ T + 1)
    (G : CodeGrowth.Growth (Qubit (T + 1) b) (RX (T + 1) b) (RZ (T + 1) b)) :
    Bounded (Strip.Books G T) (budget (T + 2) + budget (T + 2)) := by
  have p : Fintype.card (Qubit (T + 1) b) ≤ 5 * (T + 2) ^ 2 := by
    simp only [Qubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (show b + 1 ≤ T + 2 by omega))
      (Nat.mul_le_mul_left _ h)).trans ?_
    ring_nf
    omega
  have x : Fintype.card (RX (T + 1) b) ≤ 3 * (T + 2) ^ 2 := by
    simp only [RX, Fintype.card_prod, Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ (show b + 1 ≤ T + 2 by omega)).trans ?_
    ring_nf
    omega
  have z : Fintype.card (RZ (T + 1) b) ≤ 3 * (T + 2) ^ 2 := by
    simp only [RZ, Fintype.card_prod, Fintype.card_fin]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    ring_nf
    omega
  exact Bounded.pair (room (growX G T) z p (volume p z))
    (room (growZ G T) x p (volume p x))

theorem Bounded.weaken {S : Type} {i j : ℕ} (a : Bounded S i) (h : i ≤ j) : Bounded S j := by
  obtain ⟨t, ht⟩ := a
  exact ⟨t, ht.trans (Nat.pow_le_pow_right (by decide) h)⟩

theorem stage {K : ℕ} (i : Fin K) :
    Bounded (Strip.Books (G₁ (Nat.le_succ (i.val + 1))) (i.val + 1)) (maxBits (K + 2)) ∧
    Bounded (Strip.Books (G₂ (Nat.le_succ (i.val + 1))) (i.val + 1)) (maxBits (K + 2)) := by
  have e : budget (i.val + 1 + 2) + budget (i.val + 1 + 2) ≤ maxBits (K + 2) := by
    have := monotone_budget (show i.val + 1 + 2 ≤ K + 2 by omega)
    unfold maxBits
    omega
  exact ⟨(rectangle (Nat.le_succ _) (G₁ (Nat.le_succ (i.val + 1)))).weaken e,
    (rectangle le_rfl (G₂ (Nat.le_succ (i.val + 1)))).weaken e⟩

end SurfaceComputation.Frontier
