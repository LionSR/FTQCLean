/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Headline
import FTQCLean.FT.AharonovBenOr.Network.Response.PostJoint
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Clock

/-!
# Absorbing local output operators at the actual last occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable {d' : Hardware G J} {h : J → Bool}

theorem absorb_bank (u : Net G J A B) {L : Pull Q A B} (hl : L ∈ u.full d' h)
    (X Y : B → Mat Q Q) (hx : ∀ b, u.struck h b = false → X b = 1)
    (hy : ∀ b, u.struck h b = false → Y b = 1) :
    L.comp (sandwich (bank X) (bank Y)) ∈ u.full d' h := by
  induction u with
  | gate j g =>
    by_cases hj : h j = true
    · rw [Net.full, ite_eq_left hj]
      exact Submodule.mem_top
    have he := Bool.eq_false_iff.mpr hj
    rw [funext fun i => hx i he, funext fun i => hy i he, bank_one,
      sandwich_one, LinearMap.comp_id]
    exact hl
  | thenDo u v _ hv =>
    have he : (u.thenDo v).full d' h ≤ ((u.thenDo v).full d' h).comap
        (cascade.flip (sandwich (bank X) (bank Y))) := by
      apply paired_le
      intro M hm N hn
      exact Net.full_seq hm (hv hn X Y hx hy)
    exact he hl
  | both u v hu hv =>
    have he : (u.both v).full d' h ≤ ((u.both v).full d' h).comap
        (cascade.flip (sandwich (bank X) (bank Y))) := by
      apply paired_le
      intro M hm N hn
      have hU := hu hm (fun b => X (.inl b)) (fun b => Y (.inl b))
        (fun b => hx (.inl b)) (fun b => hy (.inl b))
      have hV := hv hn (fun b => X (.inr b)) (fun b => Y (.inr b))
        (fun b => hx (.inr b)) (fun b => hy (.inr b))
      have he := Net.full_both hU hV
      rw [pullPair_comp, pullPair_sandwich] at he
      rw [bank_side X, bank_side Y]
      exact he
    exact he hl
  | wires u i o hu =>
    obtain ⟨L, hl, rfl⟩ := hl
    have hU := hu hl (X ∘ o.symm) (Y ∘ o.symm)
      (fun b hb => hx _ (by rw [Net.struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
      (fun b hb => hy _ (by rw [Net.struck, Function.comp_apply, Equiv.apply_symm_apply, hb]))
    have he := Net.full_wires i o hU
    rw [realign_comp i o o, realign_sandwich, rename_bank, rename_bank] at he
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at he
    exact he

theorem absorb (u : Net G J A B) {L : Pull Q A B} (hl : L ∈ u.full d' h)
    {s : B → Bool} (hs : ∀ b, u.struck h b = false → s b = false)
    {M N : Act Q B B} (hm : M ∈ onMask s Q) (hn : N ∈ onMask s Q) :
    L.comp (sandwich M N) ∈ u.full d' h := by
  refine sandwich_left N ?_ hm
  rintro _ ⟨X, hx, rfl⟩
  refine sandwich_right (bank X) ?_ hn
  rintro _ ⟨Y, hy, rfl⟩
  exact absorb_bank u hl X Y (fun i hi => hx i (hs i hi)) (fun i hi => hy i (hs i hi))

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
