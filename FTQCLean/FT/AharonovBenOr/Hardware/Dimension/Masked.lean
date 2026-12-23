/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Sparse
import FTQCLean.FT.AharonovBenOr.Network.Basis.Masked

/-!
# Occurrence numbers survive the change of alphabet

The mask is on the packed physical occurrences. Its support goes
through the existing address map, with no new choice of representatives.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

open PhysicalClock SignedClock SupportedChannel

namespace Entrance

variable (a : Adapter Q T) [Nonempty S] [Nonempty A] [Nonempty B]

variable (P : Book G S m) (L R : Reader G S m) {c : Coding Q S}
    [DecidableEq J] [Fintype J]

theorem guard_masked_run (u : Net G J A B) (d : Hardware (G.guard a) (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) :
    let i := address m r ((J ⊕ A) ⊕ B)
    let b := (addressed P L R r u).enumerate
    ((physical P L R r u).guard a).run (enabled (mask (fun _ => .actual) F)) d =
      ((executed P L R r u).guard a).run (flags P L R u F) ((d.via b).via i) := by
  intro i b
  let h := flags P L R u F ∘ i.symm
  have he (j) (hj : j ∈ ((addressed P L R r u).guard a).events) :
      enabled (mask (fun _ => .actual) F) (b j) = h j := by
    rw [Net.guard_events] at hj
    rw [Bool.eq_iff_iff, show h j = flags P L R u F (i.symm j) from rfl, struck]
    rw [show address m r ((J ⊕ A) ⊕ B) (i.symm j) = j from i.apply_symm_apply j]
    conv_rhs => rw [← show (b j).val = j from Net.enumerate_val hj]
    simp [enabled, mask]
  rw [physical, Net.packed, Net.guard_index, Net.run_index _ _ _ h d he,
    addressed, Net.guard_index]
  exact Net.run_index _ _ _ _ _ (fun j _ => by simp [h, i])

theorem guard_masked [Finite O] [DecidableEq O] {D : Companion G} (l : P.LocalRule c.cut k)
    (hc : c.Margin) (hl : L.Writes c k) (hr : R.Correct c k) (hp : P.Aligned D)
    (u : Net G J A B) (hu : Completed D (front u))
    (x : Wire A Q) (f : Wire B Q → O) (d : Hardware (G.guard a) (Occurrence P L R r u))
    (F : Finset (Occurrence P L R r u)) (hg : coarse (locate P L R r u) k F = ∅) :
    ((physical P L R r u).guard a).reports d (density (a.input (repetition S r x)))
      (f ∘ R.ballot r B ∘ a.output) (mask (fun _ => .actual) F) =
      expected u x f := by
  rw [Net.reports, guard_masked_run, ← expected_front u]
  exact sparse_guard a l hc hl hr hp hu (initial J A B) (final J A B) x f
    ((classified _).mp hg) _

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
