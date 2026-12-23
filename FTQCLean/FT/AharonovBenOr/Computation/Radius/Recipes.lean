/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Radius.Blank
import FTQCLean.FT.AharonovBenOr.Computation.Book.MatchedSchedule

/-!
# Common duration for the entire supplied alphabet with larger spread
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

variable (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)

local instance holdSlot : Nonempty one.Carrier := ⟨()⟩

def waitWide (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Tile (alphabet W).clocked h.code 1
      (Submodule.span ℂ (Set.range (Alphabet.idle Q).op)) ℓ := by
  let _ := h.sites
  refine Tile.finalTick (Tile.scaled h.hold_timed h.positive ?_)
  intro n hn M hm
  exact h.hold_step hl hq (single_op_mem (1 : Act Q one one)) hn hm

def wideTiles (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Recipes (alphabet W).clocked h.code 1 ℓ := by
  let _ := h.sites
  let _ := h.universal.fan_in
  have hk : ℓ ≤ q := (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq
  intro g
  rcases g with _ | (u | _ | _ | _)
  · exact h.waitWide hl hq
  · change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single u.val.val).op)) ℓ
    refine Tile.scaled (B := W.arity) (A := W.arity) (h.armed_timed u) h.positive ?_
    intro n hn M hm
    exact h.armed_step u hl hq (single_op_mem u.val.val) hn hm
  · exact h.waitWide hl hq
  · let x := loadWord (A := one) (Q := Q) (fun _ => W.blank)
    change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single x).op)) ℓ
    refine Tile.scaled (B := one) (A := start) h.startWide_timed h.positive ?_
    intro n hn M hm
    exact h.startWide_step hn hk (single_op_mem x) hm
  exact (h.discardTile hk).limit h.positive

theorem wide_tail (t : ℕ) : WaitTail ((h.wideTiles hl hq none).make t) := by
  let _ := h.sites
  exact tail_parallel (tail_delay (alphabet W) S t) one

def widePlan (hf : W.letters.Finite) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q) :
    Prepared W h.code 1 ℓ :=
  let _ := clockedFinite hf
  Recipes.prepare (W := W) (h.wideTiles hl hq) (h.wide_tail hl hq)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
