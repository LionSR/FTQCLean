/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Headline

/-!
# Actual terminal error, disjoint locations and the danger of a signed union bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

#check stored_symbols
#check Relay.delivers
#check Relay.coherent
#check Relay.stochastic
#check Family.parallel
#check Relay.alarm_charge

example (x : Q) : IsEmpty (Relay x 0) := by
  refine ⟨fun z => ?_⟩
  have hp := z.circuit.ticks_pos
  rw [z.clock] at hp
  exact Nat.lt_irrefl _ hp

/-- A marked last rest admits an actual wrong output. Omitting that
location from the alarm would invalidate the path assertion. -/
example (x a b : Q) (h : a ≠ b) :
    ∃ M ∈ (idle x).path (fun i => decide (i = 0)),
      M (fun _ => b) (fun _ => a) ≠ 0 ∧ b ≠ a := by
  refine ⟨Matrix.single (fun _ => b) (fun _ => a) 1, ?_, ?_, h.symm⟩
  · exact True.intro
  simp

/-- A bad terminal consumes an entire incidence in the proof. -/
example (z : Relay x t) : z.alarm {Sum.inr ()} :=
  Or.inr ⟨(), mem_toRight.mpr (mem_singleton_self _)⟩

example : ¬ UniqueTag (S := Ports.of Bool) (fun _ (_ : Unit) => ()) := by
  intro h
  exact Bool.false_ne_true (h false () true () rfl).1

/-- The two single-site inclusive sums are both 1/2. Their signed
union has mass 5/4 with total mass one. -/
example : ¬ Charge (Finset.Nonempty (α := Bool)) (1 / 2) 1 := by
  let W (F : Finset Bool) : ℝ := if F.card = 1 then 3 / 4 else -(1 / 4)
  have he : (univ : Finset (Finset Bool)) =
      {∅, {false}, {true}, {false, true}} := by decide
  have hs (g : Finset Bool → ℝ) :
      ∑ i, g i = g ∅ + (g {false} + (g {true} + g {false, true})) := by
    rw [he, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
  intro h
  have hw : SignedClock.Bounded Seam.absolute W 1 (1 / 2) := by
    intro S
    have hm : S ∈ (univ : Finset (Finset Bool)) := mem_univ S
    rw [he] at hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;>
      norm_num [Seam.absolute, sum_filter, hs, W, Finset.subset_iff]
  have hx := h ℝ Seam.absolute W zero_le_one hw
  norm_num [Seam.absolute, sum_filter, hs, W] at hx

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
