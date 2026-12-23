/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Active

/-!
# An ideal auxiliary gate consumes any allowed incident radius without a new charge
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {c : Code Q S} {P : Book G S m} {p : J → Bool}

variable [DecidableEq J]

def seen (j : J) (g : G.Symbol) (f : G.input g → Rule J m 1) (hj : p j)
    (t : Trace P c ℓ w (.gate j g) f) : Watch P c ℓ w (.gate j g) p f where
  out := t.out
  marks := t.marks
  charge a := by simpa [Net.events, hj] using t.charge a
  fits a z hz := by
    have h := t.fits a z (by simpa [Net.events, hj] using hz)
    rw [Book.grow, Net.path_index, retain_on hj, Net.path, retain, hj, Bool.true_and]
    rw [Book.grow, Net.path_index, Net.path] at h
    exact h

theorem quiet (hp : Holds P c ℓ) (g : G.Symbol) :
    grouping ((P.recipe g).path (fun _ => false)) ≤
      lanes c ℓ (fun _ => 1) (alphabetSpace G g) := by
  obtain ⟨s, hn, hh⟩ := hp g (fun _ => false)
  rw [tally_false] at hn
  cases s with
  | quiet => exact hh (by simp [Signal.cost])
  | _ => simp [Signal.cost] at hn

def unseen (hl : 1 ≤ ℓ) (hp : Holds P c ℓ) (j : J)
    (g : G.Symbol) (f : G.input g → Rule J m 1) (hj : p j = false) :
    Watch P c ℓ w (.gate j g) p f where
  out := fun _ => Rule.zero
  marks := fun _ => Rule.zero
  charge a := by simp [Net.events, hj, paid, strikes, heat_zero]
  fits a z _ := by
    rw [Book.grow, Net.path_index, retain_off hj, Net.path, retain, hj]
    have ha (i : G.input g) : level ℓ f a i ≤ ℓ := by
      unfold level
      split <;> omega
    exact ⟨Fit.good ha (quiet hp g), fun _ _ => rfl⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
