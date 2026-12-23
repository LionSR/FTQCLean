/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Sparse
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Grid
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits

/-!
# Joint sparse accuracy for the installed register representation

The damaged set lives on the actual occurrence numbers. First collect
digits into registers, then transport both stages back to the address
tree and use the same damage test for correction and readout.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open PhysicalClock SupportedChannel

namespace Entrance

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    (P : Book G S m) (L R : Reader G S m)

theorem guard_accounts (a : Adapter Q T) (u : Net G J A B)
    (F : Finset (Occurrence P L R r u)) {M : Device T (region S r A) (region S r B)}
    (hm : ((physical P L R r u).guard a).Accounts ((G.guard a).intact _)
      (fun j => decide (j ∈ F)) M) :
    ((executed P L R r u).guard a).Accounts ((G.guard a).intact _) (flags P L R u F) M := by
  let i := address m r ((J ⊕ A) ⊕ B)
  let b := (addressed P L R r u).enumerate
  let h := flags P L R u F ∘ i.symm
  have he (j) (hj : j ∈ ((addressed P L R r u).guard a).events) :
      decide (b j ∈ F) = h j := by
    rw [Net.guard_events] at hj
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (i.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (i.symm j) = j from i.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp
  rw [physical, Net.packed, Net.guard_index] at hm
  have ha := Net.index_accounts _ b _ _ he hm
  rw [addressed, Net.guard_index] at ha
  exact Net.index_accounts _ i _ _ (fun j _ => by simp [h, i]) ha

theorem sparse_digits (a : Adapter Q (words E T))
    [Finite O] [DecidableEq O] {c : Coding Q S} {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (x : Wire A Q) (f : Wire B Q → O) (F : Finset (Occurrence P L R r u))
    (hg : coarse (locate P L R r u) k F = ∅)
    {N : Device T (grid (region S r A) E) (grid (region S r B) E)}
    (hn : (a.expand (physical P L R r u)).Accounts ((a.gates G).intact _)
      (fun j => decide (j ∈ F)) N) :
    born (f ∘ R.ballot r B ∘ a.read) (N.map (density (a.load (repetition S r x)))) =
      expected u x f := by
  have hm := guard_accounts P L R a u F
    (Net.unroll_accounts (L := G.guard a) (u := (physical P L R r u).guard a) hn)
  change born ((f ∘ R.ballot r B ∘ a.output) ∘ collect (region S r B) E T)
    (N.map (density ((collect (region S r A) E T).symm (a.input (repetition S r x))))) = _
  rw [density_unroll, born_blocks, ← regroup_apply, ← expected_front u]
  exact sparse_full a l hc hl hr hp hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) hm

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
