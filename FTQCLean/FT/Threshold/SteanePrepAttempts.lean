/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepLogical

/-! # Two resident reset factories and their first-success flag

Both native instruments execute. The classical port identifies an existing
candidate, and exhaustion retains the joint rejected branch. The discarded
old bits are Kraus indices, not information used by the selection rule. -/

open Matrix Finset QuantumCircuit Steane713.Ancilla.QIC Steane713.Ancilla.FactoryHistory
open Steane713.Syndrome Steane713.Syndrome.PauliHistory

open scoped Kronecker
open Steane713.Syndrome.HadamardRect

namespace Steane713.Ancilla.Preparation

abbrev Attempts := Bool → Seed
abbrev Raw := Word × Word

def port (v : Attempts) : Option Bool := firstAccepted
  (verifierFrame (v false).history).x (verifierFrame (v true).history).x

/-- `none` is exhaustion. On success the value is the decoded eigenvalue bit. -/
def result (a : Axis) (v : Attempts) : Option F2 := (port v).map fun b => wrong a (v b)

noncomputable def amp (v : Attempts) (m : Raw) : ℂ :=
  weight (v false).history m.1 * weight (v true).history m.2

theorem real_port {v : Attempts} {m : Raw} (nz : amp v m ≠ 0) :
    firstAccepted m.1 m.2 = port v :=
  first_success (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)

theorem amp_mass (v : Attempts) : ∑ m, Complex.normSq (amp v m) = 1 :=
  product_mass _ _ (weight_mass _) (weight_mass _)

/-- Probability of any classical payoff on the actual verification records,
before conditioning on success or forgetting the exhausted branches. -/
theorem port_law (v : Attempts) (f : Option Bool → ℝ) :
    ∑ m : Raw, Complex.normSq (amp v m) * f (firstAccepted m.1 m.2) = f (port v) := by
  trans ∑ m : Raw, Complex.normSq (amp v m) * f (port v)
  · apply sum_congr rfl
    intro m _
    by_cases nz : amp v m = 0
    · simp [nz]
    · rw [real_port nz]
  · rw [← sum_mul,amp_mass,one_mul]

theorem instrument_entry (a : Axis) (v : Seed) (p : (instrument a v).Index) (x : Joint) (y : Word) :
    (instrument a v).kraus KrausGate.ev p y x =
      if x = (records a v p).1 then weight v.history (records a v p).2 *
        act (frame a v) (ideal a) y else 0 := by
  have eq := congrFun (instrument_kraus a v p (Pi.single x 1)) y
  rw [mulVec_single_one] at eq
  by_cases h : x = (records a v p).1 <;> simpa [Pi.single_apply, h,eq_comm] using eq

/-- Matrix entries for the two distinct resident outputs. Applied to each
reference slice `d`, the only dependence on the old joint input is its exact
amplitude at the discarded word. This also applies when both reports reject. -/
theorem resident_branch (a : Axis) (v : Attempts)
    (p : (instrument a (v false)).Index) (q : (instrument a (v true)).Index)
    (d : Joint × Joint → ℂ) (y : Word × Word) :
    let r := records a (v false) p
    let s := records a (v true) q
    ((((instrument a (v false)).kraus KrausGate.ev p) ⊗ₖ
      ((instrument a (v true)).kraus KrausGate.ev q)) *ᵥ d) y =
      d (r.1,s.1) * amp v (r.2,s.2) *
        (act (frame a (v false)) (ideal a) y.1 * act (frame a (v true)) (ideal a) y.2) := by
  let r := records a (v false) p
  let s := records a (v true) q
  dsimp only
  simp only [mulVec,dotProduct,kroneckerMap_apply,instrument_entry]
  rw [sum_eq_single (r.1,s.1)]
  · simp [amp,r,s]
    ring
  · intro x _ ne
    have off : x.1 ≠ r.1 ∨ x.2 ≠ s.1 := not_and_or.mp (fun eq => ne (Prod.ext eq.1 eq.2))
    rcases off with h | h <;> dsimp only [r,s] at h <;> simp [h]
  · simp

theorem decoded_eigenstate (a : Axis) (v : Seed) (s : Sector) :
    CNOT.decodeAt s (act (frame a v) (ideal a)) =
      if s = HadamardRect.syndromeOf (frame a v) then eigenphase a (label a v) •
        BareRead.encode ((BareRead.basis a).col (wrong a v)) else 0 := by
  rw [decoded_frame,eigenstate]
  split_ifs
  · simp [BareRead.encode,smul_sum,smul_smul,wrong]
  · rfl

end Steane713.Ancilla.Preparation
