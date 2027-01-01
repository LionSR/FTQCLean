/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsShapeOrder

/-!
# Switches before the later uses of the attempts

In a circuit with selected attempts the chosen attempt is moved onto the slot at the choice
(`CSSTower.SelectCircuit.fix`). A circuit with classical control makes the move later, at the
switch of the slot qubit, its next use (`CSSTower.SelectCircuit.IsSwitched`). The two agree when
the qubits of the attempts are not used between the choice and the switch: after a choice with the
slot qubit `s` and the qubit `a` at the position of `s` in an attempt, a location acting on `a`
comes after a location acting on `s` (`CSSTower.SelectCircuit.SwitchFirst`). In the simulation of
AGP the switches are waits of the encoded locations and the later uses of the attempts are the
placeholders, which come after all of them.

## Main definitions

* `CSSTower.SelectCircuit.SwitchFirst`: every switch comes before the later uses of the qubits of
  the attempts at its position.

## Main statements

* `CSSTower.SelectCircuit.switchFirst_iff`: the condition by time steps.
* `CSSTower.Circuit.switchFirst_toSelect`: a circuit without choices has it.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 10.1, 10.2.
-/

namespace CSSTower

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-- **Every switch comes before the later uses of the qubits of the attempts at its position**:
after a choice with the slot qubit `s` and the qubit `a` at the position of `s` in an attempt, a
location acting on `a` comes after a location acting on `s`. -/
def SwitchFirst : Prop :=
  ∀ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
    C.prog = pre ++ x :: rest → ∀ g ∈ C.sel x.1, ∀ i, ∀ p ∈ g.slot.zip (g.blk i),
      ∀ (mid : List (C.L × Op C.Q)) (y : C.L × Op C.Q) (post : List (C.L × Op C.Q)),
        rest = mid ++ y :: post → p.2 ∈ y.2.supp → ∃ z ∈ mid, p.1 ∈ z.2.supp

variable {C}

/-- **The switches by time steps**: a location acting on the qubit of an attempt after the choice
comes after a location acting on the slot qubit at the same position. -/
theorem switchFirst_iff : C.SwitchFirst ↔
    ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, ∀ i, ∀ p ∈ g.slot.zip (g.blk i), ∀ y ∈ C.prog,
      C.time x.1 < C.time y.1 → p.2 ∈ y.2.supp →
        ∃ z ∈ C.prog, p.1 ∈ z.2.supp ∧ C.time x.1 < C.time z.1 ∧ C.time z.1 < C.time y.1 := by
  constructor
  · intro h x hx g hg i p hp y hy hxy hpy
    obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx
    obtain ⟨mid, post, hr⟩ := List.append_of_mem ((Circuit.mem_rest_iff hs hy).mpr hxy)
    obtain ⟨z, hz, hpz⟩ := h pre x rest hs g hg i p hp mid y post hr hpy
    have hzr : z ∈ rest := by rw [hr]; simp [hz]
    have hzP : z ∈ C.prog := by rw [hs]; simp [hzr]
    refine ⟨z, hzP, hpz, (Circuit.mem_rest_iff hs hzP).mp hzr, Circuit.time_lt_of_precedes
      ⟨pre ++ x :: mid, y :: post, by rw [hs, hr]; simp, ?_, by simp⟩⟩
    exact List.mem_map_of_mem (by simp [hz])
  · intro h pre x rest hs g hg i p hp mid y post hr hpy
    have hx : x ∈ C.prog := by rw [hs]; simp
    have hy : y ∈ rest := by rw [hr]; simp
    have hyP : y ∈ C.prog := by rw [hs]; simp [hy]
    obtain ⟨z, hz, hpz, hxz, hzy⟩ :=
      h x hx g hg i p hp y hyP ((Circuit.mem_rest_iff hs hyP).mp hy) hpy
    have hs' : C.prog = (pre ++ [x] ++ mid) ++ y :: post := by rw [hs, hr]; simp
    have hz1 := (Circuit.mem_upto_iff hs' hz).mpr hzy.le
    have hz2 : z ∉ pre ++ [x] := fun h => by
      have := (Circuit.mem_upto_iff hs hz).mp h
      omega
    have hz3 : z ≠ y := fun e => by
      rw [e] at hzy
      exact lt_irrefl _ hzy
    refine ⟨z, ?_, hpz⟩
    simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hz1 hz2
    tauto

end SelectCircuit

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- A circuit without choices has its switches before the later uses of the attempts. -/
theorem switchFirst_toSelect : C.toSelect.SwitchFirst := by
  intro _ _ _ _ g hg
  cases hg

end Circuit

end CSSTower
