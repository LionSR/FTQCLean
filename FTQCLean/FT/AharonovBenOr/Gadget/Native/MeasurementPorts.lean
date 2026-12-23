/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.PolynomialFrame
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.ReadoutCQOutput

/-!
# Physical measurement and reporting locations for a polynomial pair

Every physical qudit passes through its own terminal location before
destructive measurement. An arbitrary supported CPTP replacement there
can change the quantum state *before* measurement. The separate classical
transfer noise acts on actual paired reports, one column per location.
These are different ports of the same ledger.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open AddressedFaultSupport RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => WordPair I p
local notation "X" => (fun _ : Wire I => ZMod p)

/-- The input port of one ideal computational-basis detector. -/
def sense (i : Wire I) : Gate X where
  ports := {i}
  op := 1
  unitary := one_mem _
  supported := one_mem _

def sensors (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :
    List (Gate (fun _ : Wire I => ZMod p)) :=
  (univ : Finset (Wire I)).toList.map sense

theorem sensor_clean (g : Gate X) (h : g ∈ sensors I p) :
    ReadoutCopyOutside ∅ g.op := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact readoutCopyOutside_one

theorem sensor_column (g : Gate X) (h : g ∈ sensors I p) :
    ∃ i, g.ports ⊆ region ({i} : Finset I) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact ⟨i.2, singleton_subset_iff.mpr ((mem_region _ _).mpr (mem_singleton_self _))⟩

abbrev Sensor (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :=
  Fin (sensors I p).length

theorem sensor_count : Fintype.card (Sensor I p) = 2 * Fintype.card I := by
  simp [Sensor, sensors, Wire]

variable {A : Type} [DecidableEq A]

/-- Measurement ports on the same ledger as earlier gates. The two
embeddings retain exact original times, allowing shared flag sources. -/
structure ReadClock (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]
    (A : Type) where
  quantum : Sensor I p ↪ A
  classical : I ↪ A

def hits {L : Type} [Fintype L] (e : L ↪ A) (F : Finset A) : Finset L :=
  univ.filter fun i => e i ∈ F

variable (s : ReadClock I p A) (F : Finset A)

/-- A readout plant at a fixed draw. The classical kernel need not
factorize over the measured columns. -/
structure ReadDevices where
  measurement : Replacements (sensors I p)
  transfer : PairReportKernel (p := p) (hits s.classical F)

def faithfulTransfer (E : Finset I) : PairReportKernel (p := p) E where
  weight x y := if x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  complete x := by simp
  support x y h j := by
    have he : x = y := by simpa using h
    subst y
    simp [wordSupport]

def readSkip : ReadDevices s F := ⟨.omitAll _, faithfulTransfer _⟩

variable (l : ReadDevices s F)

def terminal := l.measurement.realize s.quantum F

theorem terminal_faults (u : (terminal s F l).Outcome) :
    faultPorts ((terminal s F l).steps u) ⊆ region (terminalMarkedColumns (terminal s F l)) := by
  intro t ht
  obtain ⟨i, hi, hp⟩ := ((terminal s F l).steps_faultPorts u t).mp ht
  exact nativeTerminal_marked_ports _ i hi hp

theorem terminal_count :
    (terminalMarkedColumns (terminal s F l)).card ≤ (hits s.quantum F).card := by
  apply (terminalMarkedColumns_card_le _ sensor_column).trans
  exact card_le_card fun i hi => mem_filter.mpr
    ⟨mem_univ _, (l.measurement.marked _ _ i).mp (mem_filter.mp hi).2⟩

/-- Incoming support from the last rectangle and two distinct readout
budgets. Overlapping columns are unioned before applying the decoder. -/
theorem read_distance (f : PolynomialFrame I p) {D : Finset I} (hd : D.card ≤ f.budget)
    (hq : (hits s.quantum F).card ≤ f.budget) (hc : (hits s.classical F).card ≤ f.budget) :
    2 * ((terminalMarkedColumns (terminal s F l) ∪ D) ∪ hits s.classical F).card ≤
      Fintype.card I - (f.degree + 1) := by
  have ha := (terminal_count s F l).trans hq
  have hb := card_union_le (terminalMarkedColumns (terminal s F l)) D
  have he := card_union_le (terminalMarkedColumns (terminal s F l) ∪ D) (hits s.classical F)
  have := f.room
  rw [f.length]
  omega

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
