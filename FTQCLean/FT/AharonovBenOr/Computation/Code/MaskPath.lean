/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.PostLedger

/-!
# One-tick path membership for every joint output channel
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem masked_tick (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (L : B → Mat Q Q) (hl : ∀ i, u.struck h i = false → L i = 1)
    (j : u.ideal.Index) : bank L * u.ideal.op j ∈ u.path h := by
  induction u with
  | gate i g =>
    rw [Net.path]
    by_cases hi : h i = true
    · rw [ite_eq_left hi]
      exact Submodule.mem_top
    rw [ite_eq_right hi, funext fun b => hl b (Bool.eq_false_iff.mpr hi), bank_one, Matrix.one_mul]
    exact Submodule.subset_span ⟨j, rfl⟩
  | thenDo u v _ _ =>
    rw [Net.ticks] at ht
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    omega
  | both u v hu hv =>
    rw [Net.ticks] at ht
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    have he := parallel_mem
      (hu (by omega) (fun b => L (.inl b)) (fun b => hl (.inl b)) j.1)
      (hv (by omega) (fun b => L (.inr b)) (fun b => hl (.inr b)) j.2)
    rw [← beside_mul] at he
    rw [bank_side L]
    exact he
  | wires u i o hu =>
    have he := route_mem o i (hu ht (L ∘ o.symm)
      (fun b hb => hl _ (by rw [Net.struck, Function.comp_apply, Equiv.apply_symm_apply, hb])) j)
    rw [← rename_mul o o i, rename_bank] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    exact he

theorem joint_tick (u : Net G J A B) (ht : u.ticks = 1) (h : J → Bool)
    (d : SliceFault Q (u.struck h)) (i : (jointLift (u.struck h) d.val).Index)
    (j : u.ideal.Index) :
    (jointLift (u.struck h) d.val).op i * u.ideal.op j ∈ u.path h := by
  rw [joint_op]
  refine Submodule.span_induction (p := fun m _ => m * u.ideal.op j ∈ u.path h)
    ?_ ?_ ?_ ?_ (lift_mem _ _)
  · rintro _ ⟨L, hl, rfl⟩
    exact masked_tick h u ht L hl j
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact (u.path h).add_mem hx hy
  intro c x _ hx
  rw [Matrix.smul_mul]
  exact (u.path h).smul_mem c hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
