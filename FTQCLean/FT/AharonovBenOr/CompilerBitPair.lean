/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitArchive
import FTQCLean.FT.AharonovBenOr.CompilerBitRestore

/-!
# Polynomial-time closure under pairing
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {x y z h u v : Bits}

def Block.exchange :=
  (((move main tmp).seq restoreRaw).seq (move tmp aux)).seq
    ((push keep false).seq (scan aux stamp))

theorem Runs.exchange (y x h : Bits) :
    Runs Block.exchange (store y (pair x.reverse h) [] []) (store x (pair y.reverse h) [] [])
      (13 * y.length + 7 * x.length + 6) := by
  have h₁ := Runs.transfer (by decide : main ≠ tmp) (store y (pair x.reverse h) [] [])
  have h₂ := Runs.transfer (by decide : tmp ≠ aux) (store x h y.reverse [])
  simp only [set_main, set_tmp, set_aux, store_main, store_tmp, store_aux,
    List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
  have h₃ := (Runs.write_keep x h [] y false).seq (Runs.save_aux y x (false :: h))
  apply (((h₁.seq (Runs.restore_raw x h _ _)).seq h₂).seq h₃).mono
  omega

def Block.splitApply (P Q : Block) :=
  (((copy.seq P).seq exchange).seq Q).seq join

theorem Runs.splitApply {P Q : Block}
    (hf : ∀ h, Runs P (store x h [] []) (store y h [] []) n)
    (hg : ∀ h, Runs Q (store x h [] []) (store z h [] []) m) (h : Bits) :
    Runs (Block.splitApply P Q) (store x h [] []) (store (pair y z) h [] [])
      (17 * x.length + 20 * y.length + n + m + 12) := by
  apply (((((Runs.copy x h).seq (hf _)).seq (Runs.exchange y x h)).seq
    (hg _)).seq (Runs.join y z h)).mono
  omega

theorem Fast.pair {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {f : α → β} {g : α → γ} (hf : Fast a b f) (hg : Fast a c g) :
    Fast a (both b c) fun x => (f x, g x) := by
  obtain ⟨hl, P, s, hs, hp⟩ := hf
  obtain ⟨hm, Q, t, ht, hq⟩ := hg
  refine ⟨?_, Block.splitApply P Q, _,
    (((((Bound.const _ 17).mul (Bound.same _)).add
      ((Bound.const _ 20).mul hl)).add hs).add ht).add (Bound.const _ 12),
    fun x h => Runs.splitApply (hp x) (hq x) h⟩
  simp only [both, pair_length]
  exact (((Bound.const _ 2).mul hl).succ).add hm

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
