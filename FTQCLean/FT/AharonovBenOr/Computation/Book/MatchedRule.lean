/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.MatchedBook

/-!
# Preserving local reduction at every retained and discarded port
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Released

variable {P : Book (alphabet W).clocked S m} (d : Released (P.recipe none))

theorem rule [Nonempty Q] {c : Code Q S} {u : Script G S S}
    (hp : P.LocalRule (cut c ρ) k) (hc : Corrects c q u)
    (hr : RecoveryRange c u) (hk : ρ ≤ q) :
    d.book.LocalRule (cut c ρ) k := by
  intro g a ha
  rcases g with _ | (x | _ | _ | _)
  · rintro _ ⟨M, hm, rfl⟩
    change M ∈ ((P.recipe none).wires (Equiv.refl _) (Equiv.refl _)).path a at hm
    rw [Net.path] at hm
    obtain ⟨N, hn, rfl⟩ := hm
    exact hp none a ha (blocks_mem hn)
  · exact hp (some (Instruction.apply x)) a ha
  · exact hp (some Instruction.wait) a ha
  · exact hp (some Instruction.fresh) a ha
  exact fun M _ => through_discard hc hr hk M

end Released

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)

variable (hf : W.letters.Finite) (hq : 2 * k ≤ q)

local instance retainedOne : Nonempty one.Carrier := ⟨()⟩

theorem wait_tail (t : ℕ) : WaitTail ((h.tiles hq none).make t) := by
  let _ := h.sites
  exact tail_parallel (tail_delay (alphabet W) S t) one

end Definition20

structure Prepared (W : SetUp Q) (c : Code Q S) (k : ℕ) (radius : ℕ := k)
    extends Layout (alphabet W).clocked c k radius where
  tail : WaitTail (script none)

def Recipes.prepare [Finite (alphabet W).clocked.Symbol] {c : Code Q S}
    (v : Recipes (alphabet W).clocked c k ρ)
    (ht : ∀ t, WaitTail ((v none).make t)) : Prepared W c k ρ :=
  ⟨v.layout, ht (v.layout.time - (v none).duration)⟩

def Definition20.prepared (h : Definition20 (alphabet W) W S q 1)
    (hf : W.letters.Finite) (hq : 2 * k ≤ q) : Prepared W h.code k :=
  let _ := clockedFinite hf
  Recipes.prepare (W := W) (c := h.code) (k := k) (h.tiles hq) (h.wait_tail hq)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
