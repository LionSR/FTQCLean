/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ComputationReserveLate

/-!
# One shared fault allowance through reservation, both gates and release
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

variable (h : Definition20 (alphabet W) W S q ℓ)
    [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

def guard (e : W.arity ≃ Unit ⊕ D) (g : W.letters) :
    Program (alphabet W).clocked (block Q S) (block Q S) :=
  ((first h e g).seq (run h (undo h g))).seq (release W S e)

theorem restore (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {e : W.arity ≃ Unit ⊕ D} {g : W.letters}
    {M : Act Q S S} (hn : n ≤ 1) (hm : Branch (guard h e g).net n M) :
    ∃ L T, Reads h.code ℓ L ∧ T ∈ sector h.code (n * ℓ) ∧ M = T * L := by
  have hv : (guard h e g).act n M := ⟨M, hm, rfl⟩
  obtain ⟨i, j, P, R, rfl, hp, hr, rfl⟩ := Program.seq_act hv
  obtain ⟨a, b, F, N, rfl, hf, hu, rfl⟩ := Program.seq_act hp
  by_cases ha : a = 0
  · subst a
    rw [Nat.zero_add] at hn ⊢
    have hq' := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
    exact late h hl hq' hn hf hu hr
  have hb : b = 0 := by omega
  have hj : j = 0 := by omega
  subst b j
  obtain ⟨L, hL, he⟩ := early h hl hq (by omega) hf hu hr
  exact ⟨L, h.code.embed, hL, sector_own _ _, he⟩

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
