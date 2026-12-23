/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Response
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Schedule

/-!
# The output ports of a faulty time slice

The idle on an occupied wire is a genuine vertex. A trace has no
output port on which the post-gate noise of this slice can act.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Net

def struck (h : J → Bool) : {A B : Ports} → Net G J A B → B → Bool
  | _, _, .gate j _ => fun _ => h j
  | _, _, .thenDo _ v => struck h v
  | _, _, .both u v => Sum.elim (struck h u) (struck h v)
  | _, _, .wires u _ o => struck h u ∘ o

theorem ticks_pos (u : Net G J A B) : 0 < u.ticks := by
  induction u with
  | gate _ _ => exact Nat.one_pos
  | thenDo _ _ a _ => exact Nat.add_pos_left a _
  | both _ _ a _ => exact lt_of_lt_of_le a (le_max_left _ _)
  | wires _ _ _ a => exact a

theorem post_product (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (X Y : B → Mat Q Q) (hx : ∀ b, u.struck h b = false → X b = 1)
    (hy : ∀ b, u.struck h b = false → Y b = 1) :
    u.ideal.adjoint.map.comp (sandwich (bank X) (bank Y)) ∈ u.response h := by
  induction u with
  | gate j g =>
    by_cases hj : h j = true
    · exact response_hit hj g _ _
    have he := Bool.eq_false_iff.mpr hj
    rw [funext fun i => hx i he, funext fun i => hy i he, bank_one,
      sandwich_one, LinearMap.comp_id]
    exact response_ideal _ _
  | thenDo u v _ _ =>
    rw [ticks] at ht
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    omega
  | both u v hu hv =>
    rw [ticks] at ht
    have ht' := u.ticks_pos
    have ht'' := v.ticks_pos
    have hU := hu (by omega) (fun b => X (.inl b)) (fun b => Y (.inl b))
      (fun b => hx (.inl b)) (fun b => hy (.inl b))
    have hV := hv (by omega) (fun d => X (.inr d)) (fun d => Y (.inr d))
      (fun d => hx (.inr d)) (fun d => hy (.inr d))
    have he := response_both hU hV
    rw [pullPair_comp, pullPair_pull, pullPair_sandwich] at he
    rw [bank_side X, bank_side Y]
    exact he
  | wires u i o hu =>
    have hU := hu ht (X ∘ o.symm) (Y ∘ o.symm)
      (fun b hb => hx _ (by rw [struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
      (fun b hb => hy _ (by rw [struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
    have he := response_wires i o hU
    rw [realign_comp i o o, realign_pull, realign_sandwich, rename_bank, rename_bank] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    exact he

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
