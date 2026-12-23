/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.SignedWeights

/-!
# Nonmonotone decisions, signed coefficients and depth
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Seam PhysicalClock SignedClock RecordChronology

private def two : Unit → Rule Unit 3 1 :=
  fun _ => Rule.fromSlot () (fun a => decide (tally a = 2))

-- One more child changes a marked gate back to an unmarked gate.
example :
    let a : Record Unit 3 := fun x => decide (x.2.val < 2)
    let b : Record Unit 3 := fun _ => true
    (∀ i, a i = true → b i = true) ∧ (two ()).run a ∧ (two ()).run b = false := by
  exact ⟨fun _ _ => rfl, by decide, by decide⟩

private theorem two_gain : Gain (confine univ two) univ univ := by
  apply gain_internal
  intro a
  rw [paid, strikes, Fintype.sum_unique, Fintype.sum_unique]
  change 2 * (decide (tally (Seam.slot a ()) = 2)).toNat ≤ tally (Seam.slot a ())
  by_cases h : tally (Seam.slot a ()) = 2 <;> simp [h]

-- Inclusive signed contraction cannot use upward closure of this flag.
example {N : Type} [AddCommGroup N] (g : Gauge N)
    (V : Finset (Unit × Fin 3) → N) (δ : ℝ) (hp : 0 ≤ δ) (hl : δ ≤ 1)
    (hv : Weighted g V univ δ) :
    Weighted g (SignedClock.push (select (confine univ two)) V) univ (4 ^ (1 * 3) * δ ^ 2) :=
  hv.push two_gain hp hl

-- Crediting two units to a raw boundary symbol gives a false lower bound.
example : Seam.mass (∅ : Finset Unit) {()} = 1 ∧ Seam.mass (univ : Finset Unit) {()} = 2 :=
  by decide

#check Seam.Chain.estimate
#check Seam.Chain.failures
#check Seam.Chain.distance
#check Seam.nested

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
