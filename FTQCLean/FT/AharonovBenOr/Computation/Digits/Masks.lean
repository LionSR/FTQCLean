/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Names
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Agreement

/-!
# The same digit experiment on a subset of a passing draw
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
    {E : Ports}

variable {U F : Finset (Occurrence P L R r u)} {a : Adapter Q (words E T)}
    {d' : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u)}

def digitMiddle (c : Code Q S) (v : Script H S S) (a : Adapter Q (words E T))
    (u : Net G J A B) (d : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u))
    (j : InputMap.Plan T (grid (region S r A) E)) (y : Wire (grid (region S r A) E) T)
    (f : Wire B Q → O) :=
  measuredAfter ((a.expand (holding P L R r u)).primeInputs j)
    d (density y) (extract a (repeatedRead c v r B)) f

theorem read_digits (hs : Observed c v P R (front u) (Terminal.root _ (final J A B)) s)
    (hF : s.coarse (locate P L R r u) F = ∅) (hU : U ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) (j : InputMap.Plan T (grid (region S r A) E))
    (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) :
    ((a.expand (physical P L R r u)).primeInputs j).reports d' (density y)
      (f ∘ R.ballot r B ∘ a.read) (mask (active _) U) =
      digitMiddle c v a u d' j y f (mask (active _) U) := by
  rw [Net.reports, digitMiddle, measuredAfter, physical_names, holding,
    digit_run a hU _ (fun _ h => h),
    digit_run a hU (working P L r u) (part (tail P R r u) _).subset]
  exact digit_read a (repeatedRead c v r B) (repetition S r x) f (f ∘ R.ballot r B)
    (hs.report (F := pull (locate P L R r u) F) hF f)
    (guard_prefix (P := P) (L := L) a r (initial J A B) (front u) _) j y hy _

omit [Finite O] in
theorem compare_digits [Nonempty Q] (hr : RecoveryRange c v)
    (ht : Retains c v P L (front u) (initial J A B) t)
    (hF : t.coarse (locate P L R r u) F = ∅) (hU : U ⊆ F)
    (x : Wire A Q) (f : Wire B Q → O) (j : InputMap.Plan T (grid (region S r A) E))
    (y : Wire (grid (region S r A) E) T)
    (hy : InputMap.value j y = a.load (repetition S r x)) :
    digitMiddle c v a u d' j y f (mask (active _) U) = expected u x f := by
  rw [digitMiddle, measuredAfter, holding,
    digit_run a hU (working P L r u) (part (tail P R r u) _).subset,
    ← expected_front u]
  exact digit_compare ht hr a (F := pull (locate P L R r u) F) hF x f j y hy _

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
