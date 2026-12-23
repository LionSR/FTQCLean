/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineTrace

/-!
# Fresh work even for a gate with no incoming register

For an empty data bus, route just the new work register. No
fictitious wait or nonempty input is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y) [Occupied M]

theorem unique_empty [IsEmpty L.ports] (x : X) : origin L = x := by
  apply L.unpack.symm.injective
  exact funext fun i => isEmptyElim i

def vacant [IsEmpty L.ports] : Wiring L ∅ₚ where
  ports := ⟨fun x => Empty.elim x, fun i => isEmptyElim i, fun x => Empty.elim x,
    fun i => isEmptyElim i⟩
  basis := ⟨fun _ => (), fun _ => origin L, unique_empty L, fun _ => rfl⟩
  law _ i := Empty.elim i

def skipVacant [IsEmpty L.ports] : Wiring (L.pair M) M :=
  ((vacant L).pair (Wiring.refl M)).trans (Wiring.addLeft M).symm

def reserve : Program G₁ L (L.pair M) := by
  classical
  exact if h : Nonempty L.ports then
    letI : Occupied L := ⟨h⟩
    allocate L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (load M).route (vacant L) (skipVacant L M)

def returnWork : Program G₁ (L.pair M) L := by
  classical
  exact if h : Nonempty L.ports then
    letI : Occupied L := ⟨h⟩
    release L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (unload M).route (skipVacant L M) (vacant L)

variable [DecidableEq X] [DecidableEq Y]

theorem reserve_exact :
    (reserve L M).Exact (columnsOf fun x => (x, origin M)) := by
  rw [reserve]
  split
  · rename_i h
    let : Occupied L := ⟨h⟩
    exact allocate_matrix L M
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  intro A ha
  rw [(load_exact M).route _ _ _ ha]
  ext ⟨x, y⟩ z
  change (if y = origin M then (1 : ℂ) else 0) = _
  have hx := (unique_empty L x).symm.trans (unique_empty L z)
  simp [columnsOf, hx]

theorem return_row {A : Matrix X (X × Y) ℂ} (ha : (returnWork L M).act 0 A) :
    ∃ y, A = selectRow X y := by
  rw [returnWork] at ha
  split at ha
  · rename_i h
    let : Occupied L := ⟨h⟩
    exact release_matrix L M ha
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  obtain ⟨T, ht, rfl⟩ := Program.route_act ha
  obtain ⟨y, rfl⟩ := unload_row M ht
  refine ⟨y, ?_⟩
  ext x ⟨z, u⟩
  change (if y = u then (1 : ℂ) else 0) = _
  have hx := (unique_empty L x).symm.trans (unique_empty L z)
  simp [selectRow, hx]

theorem return_channel [Fintype X] [Fintype Y] :
    (returnWork L M).channel.map = (KrausFamily.traceRight X Y).map :=
  trace_family (origin L) _ (returnWork L M).channel_tp fun i =>
    return_row L M ((returnWork L M).channel_act i)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
