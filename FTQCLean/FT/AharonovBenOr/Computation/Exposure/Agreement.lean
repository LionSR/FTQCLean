/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Holding

/-!
# Exact signed cancellation separately before and after the comparison
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    [Finite O] [DecidableEq O] {u : Net G J A B}
    {t : Chain m w r (gates (initial J A B))} {s : Chain m w r (gates (final J A B))}

variable {d' : Hardware G (Occurrence P L R r u)} {E F : Finset (Occurrence P L R r u)}

def intermediate (c : Code Q S) (v : Script H S S)
    (u : Net G J A B) (d : Hardware G (Occurrence P L R r u))
    (x : Wire A Q) (f : Wire B Q → O) :=
  measuredAfter (holding P L R r u) d (density (repetition S r x)) (repeatedRead c v r B) f

theorem read_masks (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hF : s.coarse (locate P L R r u) F = ∅) (hE : E ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) :
    (physical P L R r u).reports d' (density (repetition S r x))
      (f ∘ R.ballot r B) (mask (active _) E) =
      intermediate c v u d' x f (mask (active _) E) := by
  rw [Net.reports, intermediate, measuredAfter, holding_mask]
  unfold active
  rw [masked_run,
    enlarge (inside hE) (executed P L R r u), enlarge (inside hE) (working P L r u)]
  exact local_read hs (F := pull (locate P L R r u) F) hF L (initial J A B) x f
    (selective (d'.via (numbering P L R r u)) _)

omit [Finite O] in
theorem compare_masks (ht : Compares c v P L (front u) (initial J A B) t)
    (hF : t.coarse (locate P L R r u) F = ∅) (hE : E ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) :
    intermediate c v u d' x f (mask (active _) E) = expected u x f := by
  rw [intermediate, measuredAfter, holding_mask, enlarge (inside hE), ← expected_front u]
  exact local_compare ht (F := pull (locate P L R r u) F) hF x f _

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
