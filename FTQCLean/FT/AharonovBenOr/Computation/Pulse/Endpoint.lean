/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Observe
import FTQCLean.FT.AharonovBenOr.Network.Read.Paid

/-!
# Decisions about output symbols have small neighborhoods and a common charge bound
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

variable [DecidableEq J] {e : B ↪ J} {U : Finset J} {g : J → Rule J m w} {f : B → Rule J m 1}

def report (e : B ↪ J) (U : Finset J) (g : J → Rule J m w)
    (f : B → Rule J m 1) (hw : 2 ≤ w) :=
  cover e U g (fun i => endpoint (e i) (f i) hw)

theorem report_on (hw : 2 ≤ w) (h : ∀ i, e i ∉ U) {j : J} (hj : j ∈ U) (a : Record J m) :
    flags (report e U g f hw) a j = (g j).run a := by
  rw [flags, report, cover_on h hj]

theorem report_allowance (hw : 2 ≤ w) (a : Record J m) (i : B)
    (hi : flags (report e U g f hw) a (e i) = false) :
    (f i).run a = false ∧ tally (slot a (e i)) ≤ 1 := by
  simpa [flags, report, cover_at, endpoint] using hi

theorem report_gain [Fintype J] (hw : 2 ≤ w) (h : ∀ i, e i ∉ U)
    (hc : ∀ a, 2 * paid (flags g a) U + heat f a ≤ strikes a U) (R : Reader G S m) :
    Gain (report e U g f hw) (gates e) (gates (R.below e)) :=
  gain_cover h hc fun i a => endpoint_allowance (e i) (f i) hw a R

theorem to_fresh {l : List J} (h : ∀ i, e i ∉ l) :
    ∀ i, e i ∉ l.toFinset := fun i hi => h i (List.mem_toFinset.mp hi)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
