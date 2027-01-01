/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentRead
import FTQCLean.FT.Threshold.Steane.OuterCode.ResidentNoise

/-! # Waiting faults on an accepted resident preparation

Four charged X idles over two clocks hit two wires in each of two rows.
The factory itself accepts and every downstream EC is clean. Each affected
inner EC turns its input into a weight-three residual. The resulting
computational-basis distribution decodes to one instead of zero. -/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.Preparation Steane713.Ancilla.Preparation.Nested
open Steane713.Ancilla.Preparation.Outer Steane713.Ancilla.Preparation.Outer.Resident

namespace ResidentFactoryRegression

private def factory : Outer.History := ⟨fun _ _ => clean,fun _ _ _ _ => 1,
  fun _ _ _ => 1,fun _ _ _ => 1⟩

private def cleanEC : FactoryHistory.Six := fun _ _ => ⟨0,0,0⟩

private def waitError : Holds 2 := fun k j i =>
  if (j = 0 ∨ j = 1) ∧ i.val = k.val then Pauli.X () else 1

private def history : Resident.History 2 := ⟨factory,waitError,fun _ => cleanEC⟩

private def address (k : Fin 2) (j i : Wire) : Resident.Site 2 := waitSite k j i

private def faults : Finset (Resident.Site 2) := {address 0 0 0,address 0 1 0,address 1 0 1,
  address 1 1 1}

private theorem clean_charged (p a) : (cleanEC p a).charged = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s
  change ¬ s ∈ (FactoryHistory.HalfHistory.mk (fun _ => 0) 0 0).charged
  rw [FactoryHistory.factory_only_charges]
  have empty : (0 : FactoryHistory.History).charged = ∅ := by decide +kernel
  simp [empty]

theorem original_wait_sites : Resident.Confined history faults ∧ faults.card = 4 := by
  refine ⟨⟨?_,?_,?_⟩,by decide +kernel⟩
  · constructor
    · intro b j s hs
      change s ∈ clean.path at hs
      have empty : clean.path = ∅ := by decide +kernel
      simp [empty] at hs
    · intro b k j i h
      exact (h rfl).elim
    · intro b j i h
      exact (h rfl).elim
    · intro b j i h
      exact (h rfl).elim
  · decide +kernel
  · intro j p a s hs
    change s ∈ (cleanEC p a).charged at hs
    simp [clean_charged] at hs

private def doubleX : Pauli Wire := Pauli.X 0 * Pauli.X 1

private theorem input_at (j : Wire) :
    incoming history .bit j = if j = 0 ∨ j = 1 then doubleX else 1 := by
  fin_cases j <;> decide +kernel

private theorem inactive (i : Wire) : i ∉ (FactoryHistory.normalizedEC cleanEC).activeColumns := by
  intro active
  obtain ⟨s,hit,_⟩ := active_source cleanEC (fun p a => by simp [clean_charged]) active
  simp [clean_charged] at hit

private def rowX (j : Wire) : Word :=
  if j = 0 ∨ j = 1 then (normal doubleX).val.x else 0

private theorem leaving (j : Wire) :
    (outgoing history.ec (incoming history .bit) j).x = rowX j := by
  have eq := (quiet_exponents _ inactive (incoming history .bit j)).1
  change ((FactoryHistory.normalizedEC cleanEC).out (incoming history .bit j)).x = _
  change ((FactoryHistory.normalizedEC cleanEC).out (incoming history .bit j)).x =
    (normal (incoming history .bit j)).val.x at eq
  rw [eq,input_at]
  by_cases act : j = 0 ∨ j = 1
  · simp [rowX,act]
  · simp only [rowX,act,ite_false]
    decide +kernel

theorem wait_residual :
    (normal doubleX).val.support = {0,1,6} ∧ BareRead.reported (decoded rowX) = 1 := by
  decide +kernel

theorem factory_accepts : (historyFlags history.factory).ok = true := by decide +kernel

theorem wrong_display (g : Gates history .bit) (r : Resident.Record history) (d : Old × Old → ℂ)
    (m : Words) (live : consume history .bit g r d m ≠ 0) : BareRead.Nested.display m = 1 := by
  rw [output_bit _ _ _ _ _ live,show (fun j => (outgoing history.ec (incoming history .bit) j).x) =
    rowX from funext leaving]
  exact wait_residual.2

theorem full_release_mass (g : Gates history .bit) (d : Old × Old → ℂ) :
    (∑ x : Old × Old, ∑ s : LowerRecords, ∑ m, ∑ t : Readings,
      vecNormSq (consume history .bit g ⟨(recordEquiv history.factory).symm (x,s),m,t⟩ d) *
        (if (flags (select s) m).ok then (1 : ℝ) else 0)) = vecNormSq d := by
  simpa only [factory_accepts,ite_true,mul_one] using
    recorded_law history .bit g d (fun f => if f.ok then 1 else 0)

/-- For the actual deterministic gate paths, full released mass is on the
wrong decoded bit. Computational-basis coordinates diagnose the state that
the consumer returns. -/
theorem released_wrong_mass (d : Old × Old → ℂ) :
    let g := gates history .bit
    (∑ x : Old × Old, ∑ s : LowerRecords, ∑ m, ∑ t : Readings,
      (∑ u, if BareRead.Nested.display u = 1 then Complex.normSq
        (consume history .bit g ⟨(recordEquiv history.factory).symm (x,s),m,t⟩ d u) else 0) *
          (if (flags (select s) m).ok then (1 : ℝ) else 0)) = vecNormSq d := by
  let g := gates history .bit
  have bit (r : Resident.Record history) :
      (∑ u, if BareRead.Nested.display u = 1 then Complex.normSq (consume history .bit g r d u)
        else 0) = vecNormSq (consume history .bit g r d) := by
    apply sum_congr rfl
    intro u _
    by_cases nz : consume history .bit g r d u ≠ 0
    · simp [wrong_display g r d u nz]
    · simp [not_ne_iff.mp nz]
  refine Eq.trans ?_ (full_release_mass g d)
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro t _
  exact congrArg (· * (if (flags (select s) m).ok then (1 : ℝ) else 0))
    (bit ⟨(recordEquiv history.factory).symm (x,s),m,t⟩)

end ResidentFactoryRegression
