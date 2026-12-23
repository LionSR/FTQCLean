/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Post.Tick
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedReadout

/-!
# From independent matrix factors to a single physical fault

A single joint channel on the marked output wires can realize each
matrix-unit term with the identity on all other wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def sliceBasis (u : Net G J A B) (h : J → Bool) : Set (Act Q B A) :=
  {M | ∃ (d : SliceFault Q (u.struck h)) (j : (jointLift (u.struck h) d.val).Index)
    (k : u.ideal.Index), M = (jointLift (u.struck h) d.val).op j * u.ideal.op k}

theorem restricted_bank (s : B → Bool) (L : B → Mat Q Q)
    (hl : ∀ i, s i = false → L i = 1) :
    bank L = liftActive s (bank (fun i : active s => L i.val)) := by
  have he : (fun i : inactive s => L i.val) = fun _ => 1 :=
    funext fun i => hl _ (Bool.eq_false_iff.mpr i.property)
  ext a b
  rw [bank_restrict s, he, bank_one]
  rfl

theorem realize_lift (u : Net G J A B) (h : J → Bool) (k : u.ideal.Index)
    (P : Act Q (active (u.struck h)) (active (u.struck h))) :
    liftActive (u.struck h) P * u.ideal.op k ∈ Submodule.span ℂ (sliceBasis u h) := by
  rw [Matrix.matrix_eq_sum_single P, map_sum, Matrix.sum_mul]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [map_sum, Matrix.sum_mul]
  refine Submodule.sum_mem _ fun y _ => ?_
  have he : Matrix.single x y (P x y) = P x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, Matrix.smul_mul]
  let K := SupportedChannel.compute (fun _ : Wire (active (u.struck h)) Q => x)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨K.channel, K.tp⟩, (y, ()), k, rfl⟩)

theorem slice_spans (u : Net G J A B) (ht : u.ticks = 1) (h : J → Bool) :
    u.path h ≤ Submodule.span ℂ (sliceBasis u h) := by
  refine (post_tick u ht h).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨L, k, hl, rfl⟩
  rw [restricted_bank (u.struck h) L hl]
  exact realize_lift u h k _

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
