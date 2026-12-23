/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Threshold

/-!
# Check the raw-input compiler and distinguish the fault-free candidates
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Selector Launch

#check Definition20.theorem12_13_selected
#check Definition20.theorem14_selected
#check Definition20.theorem14_selected_universal
#check Launch.Receipt.checked
#check Launch.Built.checked
#check Launch.read_state
#check Launch.diagram
#check Launch.compiled_bank
#check Launch.invoice
#check Launch.width_bound

local instance emptyStart : IsEmpty start.Carrier := ⟨fun i => Empty.elim i⟩

/-- Keeping the same classical choice cannot realize two distinct
basis inputs, even if the rest of the circuit is completely clean. -/
example (G : Alphabet Q) (x : Q) [Nonempty A] (b c : Wire A Q) (h : b ≠ c) :
    (chosenRun (Launch.prepare G x A) x b (Launch.measure G x A)).ideal.map 1 ≠
      (chosenRun (Launch.prepare G x A) x c (Launch.measure G x A)).ideal.map 1 := by
  rw [read_state, read_state, Entrance.density_formula, Entrance.density_formula]
  intro he
  have hh := congrArg (fun M : Act Q A A => M b b) he
  simp [Matrix.mul_apply, loadWord, h] at hh

/-- A nontrivial local alphabet can require wider preparation than
the original one-site source. -/
example (G : Alphabet Q) (x : Q) (h : 1 < Fintype.card Q) :
    ¬ (Launch.symbols G x).Bounded 1 := by
  intro hh
  have he := (hh (Sum.inr false)).2
  exact h.not_ge ((le_max_right _ _).trans he)

/-- Both extra logical layers occur even for a one-tick source. -/
example (x : Q) [Nonempty A] (u : Net G J A B) (ht : u.ticks = 1) :
    (Launch.program x u).ticks = 3 := by rw [Launch.program_ticks, ht]

/-- Every hardware input is a raw copy specified by the same source
address for every input. An independently supplied extra digit
would violate this equation on a constant word. -/
example (z : Seam.Panel H A B) (x : Q) :
    (fun _ : A => x) ∘ z.source = fun _ => x := rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
