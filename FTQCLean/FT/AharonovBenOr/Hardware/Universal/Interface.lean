/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Work
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineTrace

/-!
# Allocating and discarding on an empty or populated data bus
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

open PolynomialMachine (freshState report columnsOf selectRow)

variable (L : Layout Q X) (M : Layout Q Y) [Nonempty M.ports]

theorem unique_empty [IsEmpty L.ports] (x : X) : origin T L = x := by
  apply L.unpack.symm.injective
  exact funext fun i => isEmptyElim i

def vacant [IsEmpty L.ports] : Wiring L Vacuum where
  ports := ⟨fun x => Empty.elim x, fun i => isEmptyElim i, fun x => Empty.elim x,
    fun i => isEmptyElim i⟩
  basis := ⟨fun _ => (), fun _ => origin T L, unique_empty T L, fun _ => rfl⟩
  law _ i := Empty.elim i

def skipVacant [IsEmpty L.ports] : Wiring (L.pair M) M :=
  ((vacant T L).pair (Wiring.refl M)).trans (Wiring.addLeft M).symm

def reserve : Program T₁ L (L.pair M) := by
  classical
  exact if h : Nonempty L.ports then
    letI : Nonempty L.ports := h
    allocate T L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (load T M).route (vacant T L) (skipVacant T L M)

def returnWork : Program T₁ (L.pair M) L := by
  classical
  exact if h : Nonempty L.ports then
    letI : Nonempty L.ports := h
    release T L M
  else
    letI : IsEmpty L.ports := not_nonempty_iff.mp h
    (unload T M).route (skipVacant T L M) (vacant T L)

variable [DecidableEq X] [DecidableEq Y]

theorem reserve_exact :
    (reserve T L M).Exact (columnsOf fun x => (x, origin T M)) := by
  rw [reserve]
  split
  · rename_i h
    let : Nonempty L.ports := h
    exact allocate_matrix T L M
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  intro A ha
  rw [(load_exact T M).route _ _ _ ha]
  ext ⟨x, y⟩ z
  change (if y = origin T M then (1 : ℂ) else 0) = _
  have hx := (unique_empty T L x).symm.trans (unique_empty T L z)
  simp [columnsOf, hx]

theorem return_row {A : Matrix X (X × Y) ℂ} (ha : (returnWork T L M).act 0 A) :
    ∃ y, A = selectRow X y := by
  rw [returnWork] at ha
  split at ha
  · rename_i h
    let : Nonempty L.ports := h
    exact release_matrix T L M ha
  rename_i h
  let : IsEmpty L.ports := not_nonempty_iff.mp h
  obtain ⟨U, ht, rfl⟩ := Program.route_act ha
  obtain ⟨y, rfl⟩ := unload_row T M ht
  refine ⟨y, ?_⟩
  ext x ⟨z, u⟩
  change (if y = u then (1 : ℂ) else 0) = _
  have hx := (unique_empty T L x).symm.trans (unique_empty T L z)
  simp [selectRow, hx]

theorem return_channel [Fintype X] [Fintype Y] :
    (returnWork T L M).channel.map = (KrausFamily.traceRight X Y).map :=
  PolynomialMachine.trace_family (origin T L) _ (returnWork T L M).channel_tp fun i =>
    return_row T L M ((returnWork T L M).channel_act i)

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
