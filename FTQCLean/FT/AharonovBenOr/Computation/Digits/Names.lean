/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Compare
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Holding
import FTQCLean.FT.AharonovBenOr.Printer.File.Digits
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Naming

/-!
# Use the original digit numbering even in a shorter comparison run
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

variable {E : Ports}

theorem primed_names (u : Net G J A B) (i : J → I) (j : InputMap.Plan Q A) :
    (u.index i).primeInputs j = (u.primeInputs j).index i := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu, hv]
  | wires _ _ _ hu =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu]

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] [Nonempty B]
    {u : Net G J A B} {U F : Finset (Occurrence P L R r u)}

omit [Fintype J] in
theorem physical_names (P : Book G S m) (L R : Reader G S m) (r : ℕ) (u : Net G J A B) :
    physical P L R r u = (executed P L R r u).index (numbering P L R r u) := by
  exact Net.index_twice (executed P L R r u) (address m r ((J ⊕ A) ⊕ B))
    (addressed P L R r u).enumerate

theorem digit_run (a : Adapter Q (words E T)) (hU : U ⊆ F)
    (b : Net G (sites m r ((J ⊕ A) ⊕ B)) X Y) (hb : b.events ⊆ (executed P L R r u).events)
    (j : InputMap.Plan T (grid X E))
    (d : Hardware (InputMap.alphabet (a.gates G)) (Occurrence P L R r u)) :
    let i := numbering P L R r u
    ((a.expand (b.index i)).primeInputs j).run (enabled (mask (active _) U)) d =
      ((a.expand b).primeInputs j).run (Entrance.flags P L R u F)
        (selective (d.via i) (Entrance.flags P L R u U)) := by
  intro i
  have hi : a.expand (b.index i) = (a.expand b).index i := by
    rw [Adapter.expand, Net.guard_index, CircuitCode.index_unroll]
    rfl
  rw [hi, primed_names, ← enlarge (inside hU)]
  refine Net.run_index _ _ _ _ _ ?_
  intro k hk
  rw [Net.prime_events, a.events] at hk
  have he : (i k).val = address m r ((J ⊕ A) ⊕ B) k := by
    apply Net.enumerate_val
    rw [addressed, Net.events_index]
    exact List.mem_map.mpr ⟨k, hb hk, rfl⟩
  rw [Bool.eq_iff_iff, struck, ← he]
  simp [enabled, mask, active]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
