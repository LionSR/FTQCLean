/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Complete

/-!
# Theorem 11 on five qubits with native operations

Place a three-qubit letter on any ordered triple and wait on
the remaining two qubits, then expand the entire instruction
before choosing a fault record.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open LevelReduction

abbrev fivePorts := Ports.of (Fin 5)
abbrev twoPorts := Ports.of (Fin 2)
abbrev frame := Script.bus bit fivePorts

local instance fiveSpare : Nonempty twoPorts.Carrier := ⟨(0 : Fin 2)⟩

theorem five_script {g : Matrix.unitaryGroup (Fin 5 → Bool) ℂ} (hg : g ∈ five) :
    ∃ v : Script alphabet fivePorts fivePorts, v.Timed ∧ v.ticks = 3 ∧
      v.space + v.events.length ≤ 10 * Target.bill presentation twoPorts ∧
      v.ideal.map = (KrausFamily.single g.val).map := by
  let : Nonempty (Script.bus bit twoPorts).ports.Carrier := fiveSpare
  let : Nonempty bit.Carrier := ⟨false⟩
  obtain ⟨e, u, hu, rfl⟩ := hg
  let U : presentation.letters := ⟨u, hu⟩
  let P := Target.send presentation frame twoPorts e U
  let w := located (cut bit e) U.val
  have h : P.Exact w.val := by
    have h := Target.send_matrix presentation frame twoPorts e U
    rw [relabel_apply] at h
    exact h
  have ht : P.time = 1 := by
    exact Program.par_time (Target.unitary presentation U)
      (Target.hold presentation (Script.bus bit twoPorts))
      (Target.hold_time presentation (Script.bus bit twoPorts)).symm
  have he : P.charge = Target.bill presentation twoPorts :=
    Target.send_charge presentation frame twoPorts e U
  obtain ⟨v, hv, tv, ev, sv, mv⟩ := replaces.script P.net P.timed
  have hh : P.net.ticks = 1 := ht
  have bound : v.space + v.events.length ≤ 10 * Target.bill presentation twoPorts := by
    rw [sv, ← he, Program.charge, Program.space, Program.size]
    omega
  have time := tv.trans (congrArg (fun x : ℕ => 3 * x) hh)
  exact ⟨v, hv, time, bound, mv.trans (h.line.unitary_channel (u := w))⟩

/-- Section 6.4 on five qubits. The dense finite presentation is
implemented by the physical alphabet of page 1248 and explicit
one-wire waits. Each implemented operation has the same channel
as the given letter, so arbitrary scalar phases are irrelevant. -/
theorem theorem11 :
    five.Finite ∧ Universal five ∧ ∃ k : ℕ, ∀ g ∈ five,
      ∃ v : Script alphabet fivePorts fivePorts, v.Timed ∧ v.ticks = 3 ∧
        v.space + v.events.length ≤ k ∧ v.ideal.map = (KrausFamily.single g.val).map :=
  ⟨five_finite, five_universal, _, fun _ h => five_script h⟩

end

end FTQCLean.AharonovBenOr.CSSGates
