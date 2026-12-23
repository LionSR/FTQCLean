/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ExactReset

/-!
# Absorbing preexisting local operators at the first layer

A bank of site errors can be charged to the first gate touching each
site. A charge hitting an already faulty gate may be redundant.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem first_layer {u : Script G A B} {M : Act Q B A} (hm : Branch u n M)
    (L : A → Mat Q Q) (w : A → ℕ) (hl : ∀ i, w i = 0 → L i = 1) :
    ∃ b ≤ n + ∑ i, w i, Branch u b (M * bank L) := by
  induction u generalizing n with
  | gate j g =>
    by_cases e : ∀ i, L i = 1
    · rw [funext e, bank_one, Matrix.mul_one]
      exact ⟨n, Nat.le_add_right _ _, hm⟩
    obtain ⟨i, hi⟩ := not_forall.mp e
    have hw := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hp : w i ≠ 0 := fun he => hi (hl i he)
    exact ⟨1, by omega, Or.inr rfl⟩
  | thenDo u v hu _ =>
    obtain ⟨a, b, X, Y, rfl, hx, hy, rfl⟩ := hm
    obtain ⟨c, hc, ht⟩ := hu hx L w hl
    exact ⟨c + b, by omega, c, b, _, _, rfl, ht, hy, Matrix.mul_assoc _ _ _⟩
  | both u v hu hv =>
    obtain ⟨a, b, X, Y, rfl, hx, hy, rfl⟩ := hm
    obtain ⟨c, hc, ht⟩ := hu hx (fun i => L (.inl i)) (fun i => w (.inl i))
      (fun i => hl (.inl i))
    obtain ⟨d, hd, hs⟩ := hv hy (fun i => L (.inr i)) (fun i => w (.inr i))
      (fun i => hl (.inr i))
    refine ⟨c + d, ?_, c, d, _, _, rfl, ht, hs, ?_⟩
    · have he : (∑ i, w i) = (∑ i, w (.inl i)) + ∑ j, w (.inr j) :=
        Fintype.sum_sum_type w
      omega
    rw [bank_side, beside_mul]
  | wires u i o hu =>
    obtain ⟨P, hp, rfl⟩ := hm
    obtain ⟨b, hb, ht⟩ := hu hp (L ∘ i.symm) (w ∘ i.symm) (fun x => hl _)
    refine ⟨b, ?_, _, ht, ?_⟩
    · rwa [← Equiv.sum_comp i.symm w]
    rw [← rename_mul o i i, rename_bank]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
