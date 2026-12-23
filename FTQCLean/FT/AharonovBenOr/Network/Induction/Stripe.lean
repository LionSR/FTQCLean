/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Transverse

/-!
# Transverse compiler for an arbitrary nonempty site set

Each position has one gate from the original alphabet. The construction
uses a row and column permutation and an explicit tree of parallel
compositions. It introduces no high-arity implementation primitive.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S : Ports} {m : ℕ}

def stripe : ℕ → Ports
  | 0 => one
  | n + 1 => side (stripe n) one

theorem stripe_card (n : ℕ) : Fintype.card (stripe n) = n + 1 := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (stripe n ⊕ Unit) = _
    rw [Fintype.card_sum, Fintype.card_unit, ih]

def stripeOrder (S : Ports) [Nonempty S] : S ≃ stripe (Fintype.card S - 1) :=
  Fintype.equivOfCardEq (by rw [stripe_card, Nat.sub_add_cancel Fintype.card_pos])

def layStripe : (n : ℕ) → (j : stripe n ↪ Fin m) → (L : stripe n → Act Q B A) →
    (∀ i, Primitive G (L i)) → Stage G m (stripe n) A B
  | 0, j, _, w => singleColumn j (w ())
  | n + 1, j, L, w =>
    joinColumns (layStripe n (leftSlots j) (fun i => L (.inl i)) (fun i => w (.inl i)))
      (singleColumn (rightSlots j) (w (.inr ())))

theorem stripe_spec (n : ℕ) (j : stripe n ↪ Fin m) (L : stripe n → Act Q B A)
    (w : ∀ i, Primitive G (L i)) : Transverse j L (layStripe n j L w) := by
  induction n with
  | zero => exact Transverse.single j L (w ())
  | succ n ih =>
    exact Transverse.join (S := stripe n) (T := one) j L
      (ih _ _ (fun i => w (.inl i)))
      (Transverse.single _ (fun i => L (.inr i)) (w (.inr ())))

variable [Nonempty S]

def lay (j : S ↪ Fin m) (L : S → Act Q B A) (w : ∀ i, Primitive G (L i)) :
    Stage G m S A B :=
  let e := stripeOrder S
  rewireColumns e (layStripe _ (e.symm.toEmbedding.trans j)
    (fun i => L (e.symm i)) (fun i => w (e.symm i)))

theorem lay_spec (j : S ↪ Fin m) (L : S → Act Q B A) (w : ∀ i, Primitive G (L i)) :
    Transverse j L (lay j L w) := by
  let e := stripeOrder S
  exact (stripe_spec _ (e.symm.toEmbedding.trans j)
    (fun i => L (e.symm i)) (fun i => w (e.symm i))).rewire e j L
    (fun i => congrArg j (e.symm_apply_apply i))
    (fun i => congrArg L (e.symm_apply_apply i))

end

end FTQCLean.AharonovBenOr.LevelReduction
