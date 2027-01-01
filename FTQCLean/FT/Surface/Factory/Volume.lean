/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Layout

/-!
# Total number of reserved physical locations

Count all checks, instructions, growth stages and candidate branches,
including unused alternatives and all three two-patch memory steps
before each candidate instruction. This counts reserved locations.
Waits outside the specified operations are ideal.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal
open HGP.OpenPatch (Qubit)

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Layout

open SurfaceGrowth

variable {B K r k s : ℕ}

theorem instruction_card (K : ℕ) : Fintype.card (Instruction (K + 1)) ≤
    124 * (K + 2) ^ 3 := by
  have hm := card_operations (d := K + 2) (by omega)
  have hx : Fintype.card (MemSlot (K + 1) (K + 1)) ≤ 10 * (K + 2) ^ 3 := by
    exact_mod_cast card_memSlot_le (K + 2) (by omega)
  have hz : Fintype.card (MemZSlot (K + 1) (K + 1)) ≤ 10 * (K + 2) ^ 3 := by
    exact_mod_cast card_memZSlot_le (K + 2) (by omega)
  have hq : Fintype.card (SurfaceQubit (K + 1)) ≤ 2 * (K + 2) ^ 3 := by
    rw [card_surfaceQubit]
    nlinarith [Nat.zero_le (K ^ 2), Nat.zero_le (K ^ 3)]
  change Fintype.card (Operation (K + 1) (K + 1)) ≤ _ at hm
  simp only [Instruction, Frames, MemSlot, MemZSlot, FrameDem.Fault, Fintype.card_sum]
    at hx hz hm hq ⊢
  omega

theorem increase_card (i : ℕ) : Fintype.card (Increase i) ≤ 12 * (i + 3) ^ 3 := by
  simp only [Increase, Area, Frames, Qubit, RZ, RX, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring_nf
  nlinarith [Nat.zero_le i, Nat.zero_le (i ^ 2), Nat.zero_le (i ^ 3)]

theorem source_card (B K : ℕ) :
    Fintype.card (SourceAddr B K) ≤ B + 1 + 12 * (K + 2) ^ 4 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin K, 12 * (K + 2) ^ 3 := sum_le_sum fun i _ =>
        (increase_card i.val).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
    _ ≤ (K + 2) * (12 * (K + 2) ^ 3) := by
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- A full retry tree has forty-five children per level. The additive
term pays for three sets of 21,774 ports at each internal node.
Each set reserves 1,146 active instructions, three memory operations
per instruction and 1,146 waiting ports per child. -/
theorem tree_card (B K r : ℕ) :
    Fintype.card (Tree B K r) + 190000 * (K + 2) ^ 3 ≤
      45 ^ r * (Fintype.card (SourceAddr B K) + 190000 * (K + 2) ^ 3) := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ r ih =>
    change Fintype.card (Retry × ((Addr × Instruction (K + 1)) ⊕ (QRM15Point × Tree B K r))) +
      _ ≤ _
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_prod, addr_card,
      Fintype.card_prod, Fintype.card_fin, QRM15.card, pow_succ' 45 r, mul_assoc]
    have hi := instruction_card K
    omega

theorem volume (B K r k s : ℕ) :
    Fintype.card (Locations B K r k s) ≤ k * s *
      ((3 ^ r) ^ 4 * (B + 1 + 190012 * (K + 2) ^ 4)) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_sum]
  apply Nat.mul_le_mul_left
  have h₁ : 45 ^ r ≤ (3 ^ r) ^ 4 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h₂ : (K + 2) ^ 3 ≤ (K + 2) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have hi := instruction_card K
  have hs := source_card B K
  exact le_trans (by omega) ((tree_card B K r).trans (Nat.mul_le_mul h₁ (by omega)))


end Layout

end LatticeSurgery.Seam.Parallel.Register.Factory
