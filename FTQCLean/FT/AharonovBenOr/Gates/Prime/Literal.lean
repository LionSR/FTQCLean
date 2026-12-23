/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Forward
import FTQCLean.FT.AharonovBenOr.Gates.Prime.Universal

/-!
# Theorem 10 on the output of the physical interpreter

Scalar factors act trivially on channels. The closure argument
uses finite forward programs with an explicit count for every
occupied location.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PrimeGates

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "F" => ZMod p
local notation "D" => ZMod p × ZMod p
local notation "T" => (ZMod p × ZMod p) × ZMod p

open Equiv

open PolynomialDensity ClosedSubgroupTangent LevelReduction

local notation "U₂" => Matrix.unitaryGroup (ZMod p × ZMod p) ℂ
local notation "U₃" => Matrix.unitaryGroup ((ZMod p × ZMod p) × ZMod p) ℂ
local notation "M₂" => Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ

local notation "W" => Fin 5 → ZMod p
local notation "U₅" => Matrix.unitaryGroup (Fin 5 → ZMod p) ℂ

open ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame
open PolynomialMachine (cell twoCells threeCells registers)

local notation "Q" => fieldPorts p
local notation "C₁" => cell p
local notation "C₂" => Layout.pair (cell p) (cell p)
local notation "C₃" => Layout.pair (Layout.pair (cell p) (cell p)) (cell p)

def Runs (u : U₅) :=
  ∃ P : Run p, P.Line u.val ∧ 0 < P.time ∧ P.size ≤ 5 * P.time ∧ P.space = 5

theorem runs_native {u : U₅} (h : u ∈ native p) : Runs u := by
  obtain ⟨P, he, ht, hs, hw⟩ := one_tick h
  exact ⟨P, he.line, by omega, by omega, hw⟩

theorem runs_phase {u : U₅} (hu : u ∈ ScalarSet W) : Runs u := by
  obtain ⟨z, hz⟩ := hu
  have hne : z ≠ 0 := by
    intro h
    have he := Matrix.mem_unitaryGroup_iff'.mp u.property
    rw [hz, h, zero_smul, Matrix.mul_zero] at he
    exact zero_ne_one he
  obtain ⟨P, hp, ht, hs, hw⟩ := one_tick (native_one (p := p))
  refine ⟨P, ?_, by omega, by omega, hw⟩
  intro A ha
  refine ⟨z⁻¹, ?_⟩
  apply (hp A ha).trans
  change (1 : Matrix W W ℂ) = z⁻¹ • u.val
  rw [hz, inv_smul_smul₀ hne]

theorem Runs.mul {u v : U₅} (hu : Runs u) (hv : Runs v) : Runs (u * v) := by
  obtain ⟨P, hP, hp, hsp, hwp⟩ := hu
  obtain ⟨R, hR, hr, hsr, hwr⟩ := hv
  refine ⟨R.seq P, hR.seq hP, ?_, ?_, ?_⟩
  · rw [Program.seq_time]
    omega
  · rw [Program.seq_time]
    change (R.net.events ++ P.net.events).length ≤ _
    rw [List.length_append]
    exact (Nat.add_le_add hsr hsp).trans_eq (Nat.mul_add _ _ _).symm
  change max R.space P.space = 5
  rw [hwp, hwr, max_self]

theorem theorem10_native (hp : 3 < p) :
    Dense {u : U₅ | ∃ m : ℕ, 0 < m ∧ (printed p).Realizes
      (KrausFamily.single u.val : Device Q five five) m (5 * m)} := by
  let M : Submonoid U₅ :=
    ⟨⟨Set.ofPred Runs, Runs.mul⟩, runs_native native_one⟩
  have hs : Submonoid.closure (native p ∪ ScalarSet W) ≤ M :=
    Submonoid.closure_le.mpr (Set.union_subset (fun _ => runs_native) (fun _ => runs_phase))
  apply (theorem10 hp).2.1.mono
  intro u hu
  obtain ⟨P, he, ht, hs, hw⟩ : Runs u := hs hu
  exact ⟨P.time, ht, P.net, P.timed, rfl, hs, hw.trans (by decide),
    he.unitary_channel (u := u)⟩

end

end FTQCLean.AharonovBenOr.PrimeGates
