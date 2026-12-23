/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Tile

/-!
# The full installed alphabet, including both kinds of waits and the channel gates
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem single_op_mem (M : Act Q B A) :
    M ∈ Submodule.span ℂ (Set.range (KrausFamily.single M).op) :=
  Submodule.subset_span ⟨(), rfl⟩

theorem clockedFinite {W : Target.SetUp Q} (h : W.letters.Finite) :
    Finite (Target.alphabet W).clocked.Symbol := by
  let _ := h.fintype
  let f : Target.Instruction W → W.letters ⊕ Fin 3
    | .apply u => .inl u
    | .wait => .inr 0
    | .fresh => .inr 1
    | .discard => .inr 2
  let _ : Finite (Target.Instruction W) := Finite.of_injective f (by
    intro u v he
    cases u <;> cases v <;> simp_all [f])
  exact inferInstanceAs (Finite (Option (Target.Instruction W)))

variable {W : Target.SetUp Q}

open Target

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)

local instance instructionsOne : Nonempty one.Carrier := ⟨()⟩

def reserve {Y : Space Q B A} (v : Tile G h.code k Y) : Tile G h.code k Y where
  duration := v.duration + 1
  make t := v.make (t + 1)
  timed t := v.timed _
  ticks t := by rw [v.ticks]; omega
  protects t := v.protects _

def waitTile (hq : 2 * k ≤ q) :
    Tile (alphabet W).clocked h.code k
      (Submodule.span ℂ (Set.range (Alphabet.idle Q).op)) := by
  let _ := h.sites
  refine h.reserve (Tile.after (h.memory_timed k) ?_)
  intro n hn M hm
  exact h.memory_step hq (single_op_mem (1 : Act Q one one)) hn hm

def tiles (hq : 2 * k ≤ q) (g : (alphabet W).clocked.Symbol) :
    Tile (alphabet W).clocked h.code k (alphabetSpace (alphabet W).clocked g) := by
  let _ := h.sites
  let _ := h.universal.fan_in
  rcases g with _ | (u | _ | _ | _)
  · exact h.waitTile hq
  · change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single u.val.val).op))
    refine Tile.after (B := W.arity) (A := W.arity) (h.guarded_timed k u) ?_
    intro n hn M hm
    exact h.active_step u hq (single_op_mem u.val.val) hn hm
  · exact h.waitTile hq
  · let x := loadWord (A := one) (Q := Q) (fun _ => W.blank)
    change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single x).op))
    refine Tile.after (B := one) (A := start) h.blank_timed ?_
    intro n hn M hm
    exact h.blank_step hn (by omega) (single_op_mem x) hm
  exact h.discardTile (by omega)

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
