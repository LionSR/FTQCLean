/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Exposure.Restriction

/-!
# Evaluating the physical prefix in the very same occurrence space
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

variable [DecidableEq J] [Nonempty S] [Nonempty A] [Nonempty B] {u : Net G J A B}

def numbering (P : Book G S m) (L R : Reader G S m) (r : ℕ) (u : Net G J A B) :=
  (addressed P L R r u).enumerate ∘ address m r ((J ⊕ A) ⊕ B)

def holding (P : Book G S m) (L R : Reader G S m) (r : ℕ) (u : Net G J A B) :=
  (working P L r u).index (numbering P L R r u)

theorem reserved_name {i} (hi : i ∈ (working P L r u).events) :
    (numbering P L R r u i).val = address m r ((J ⊕ A) ⊕ B) i := by
  apply Net.enumerate_val
  rw [addressed, Net.events_index]
  exact List.mem_map.mpr ⟨i, (part (tail P R r u) _).subset hi, rfl⟩

theorem holding_once (hn : (executed P L R r u).events.Nodup) :
    (holding P L R r u).events.Nodup := by
  rw [holding, Net.events_index]
  refine List.Nodup.map_on (fun i hi j hj h => ?_)
    (hn.sublist (part (tail P R r u) _))
  apply (address m r ((J ⊕ A) ⊕ B)).injective
  rw [← reserved_name (R := R) hi, ← reserved_name (R := R) hj, h]

theorem holding_mask [Fintype J] (d : Hardware G (Occurrence P L R r u))
    (E : Finset (Occurrence P L R r u)) :
    (holding P L R r u).run (enabled (mask (active _) E)) d =
      (working P L r u).run (Entrance.flags P L R u E)
        (d.via (numbering P L R r u)) := by
  refine Net.run_index _ _ _ _ _ ?_
  intro i hi
  rw [Bool.eq_iff_iff, struck, ← reserved_name (R := R) hi]
  simp [enabled, mask, active]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
