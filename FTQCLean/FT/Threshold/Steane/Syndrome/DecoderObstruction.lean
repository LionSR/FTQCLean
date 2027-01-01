/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Transcript
import FTQCLean.FT.Threshold.Steane.Hadamard.ThreeRoundTransfer

/-!
# A faulty leading Steane EC can change the decoded logical state

In the repository's wire order, Hamming columns 0 and 1 sum to column 6.
Start in the single-X sector at wire 1 and fault a data wait on wire 0 before
the first bit extraction. All three raw reports select column 6. The resulting
frame leaves the weight-three logical X on wires 0, 1 and 6.
-/

open Matrix Steane713.Ancilla Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)

namespace Steane713.Syndrome.DecoderBoundary

def raw (j : Wire) : Layout.Log := { zeroLog with bit.raw := Pi.single j 1 }

def triple : Word := Pi.single 0 1 + Pi.single 1 1 + Pi.single 6 1

def firstWait (i : Wire) (M : Matrix F2 F2 ℂ) : Circuit := .fault .first .bit (.factoryWait 0 i) M

noncomputable abbrev waitX := firstWait 0 Universality.pauliX

private theorem coordinates_insert (s : Sector) (x : code.codeSpace) :
    sectorCoordinates (act (representative s) x.val) = Pi.single s x := by
  apply sectorCoordinates.symm.injective
  change assemble (sectorCoordinates _) = assemble _
  rw [assemble_coordinates, assemble_single]

/-- An arbitrary local operator at a first bit-factory data wait acts before the
first check. This holds for every raw transcript, including zero-amplitude branches. -/
theorem wait_branch (r : Transcript) (i : Wire) (M : Matrix F2 F2 ℂ) (d : Ket) :
    r.branch (firstWait i M) d = r.branch .ideal ((Layout.onWire i M).val *ᵥ d) := by
  have first (t : Layout.Log) : (Layout.RoundFault.bit (.factoryWait 0 i) M).run t d =
      Layout.RoundFault.ideal.run t ((Layout.onWire i M).val *ᵥ d) := by
    rw [Layout.RoundFault.refines, Layout.RoundFault.refines]
    rfl
  rw [r.branch_apply, r.branch_apply]
  simp only [firstWait, Circuit.run, evaluate, active, first]

def disturbance (P : Pauli Wire) (s : Sector) : Pauli Wire :=
  let Q := P * representative s
  (representative (syndromeOf Q))⁻¹ * Q

/-- The exact Pauli decoder obstruction for every input sector and every raw
transcript. After stripping the new representative one obtains a code normalizer. -/
theorem wait_pauli (r : Transcript) (i : Wire) (M : Matrix F2 F2 ℂ) (P : Pauli Wire)
    (physical : (Layout.onWire i M).val = Pauli.toMatrix P) (s : Sector) (x : code.codeSpace) :
    let u := syndromeOf (P * representative s)
    r.branch (firstWait i M) (act (representative s) x.val) =
      (if sector r.first = u then r.amplitude else 0) • act (disturbance P s) x.val := by
  let u := syndromeOf (P * representative s)
  let y : code.codeSpace := ⟨act (disturbance P s) x.val,
    StabCode.toMatrix_mulVec_mem_codeSpace (residual_normalizes _) x.property⟩
  have split : act (P * representative s) x.val = act (representative u) y.val := by
    change _ = act (representative u) (act (disturbance P s) x.val)
    rw [← act_mul]
    simp [disturbance, u]
  rw [wait_branch, physical]
  change r.branch .ideal (act P (act (representative s) x.val)) = _
  rw [← act_mul, split, Transcript.ideal_sector, coordinates_insert]
  change r.amplitude • ((Pi.single u y : Sector → code.codeSpace) (sector r.first)).val =
    (if sector r.first = u then r.amplitude else 0) • y.val
  by_cases h : sector r.first = u <;> simp [h, Pi.single_eq_of_ne]

private theorem normalizes : (Pauli.ofX triple : Pauli Wire) ∈ code.normalizer := by
  let P : Pauli Wire := Pauli.X 0 * Pauli.X 1
  have eq : (representative (syndromeOf P))⁻¹ * P = Pauli.ofX triple := by decide
  exact eq ▸ residual_normalizes P

/-- One raw branch, as a linear operation on the entire incoming logical qubit. -/
theorem physical_logical_X (x : code.codeSpace) :
    (CNOT.repeated (raw 6)).branch waitX (act (representative (sector (raw 1))) x.val) =
      scalar zeroLog ^ 3 • act (Pauli.ofX triple) x.val := by
  have h := wait_pauli (CNOT.repeated (raw 6)) 0 Universality.pauliX (Pauli.X 0) (onWire_flip 0)
    (sector (raw 1)) x
  have selected : sector (raw 6) = syndromeOf (Pauli.X 0 * representative (sector (raw 1))) := by
    decide
  have result : disturbance (Pauli.X 0) (sector (raw 1)) = Pauli.ofX triple := by decide
  simpa only [CNOT.repeated, Transcript.amplitude, selected, ite_true, and_self, result,
    show scalar (raw 6) = scalar zeroLog from rfl, pow_succ, pow_zero, one_mul] using h

private theorem triple_outside : triple ∉ S := by
  rw [← before_mem]
  decide

/-- The decoded output is outside the line of the decoded input on a nonzero
physical transcript. The input has a single exact sector and the output has sector zero. -/
theorem decoder_counterexample :
    ∃ (x y : code.codeSpace) (d : Ket), sectorCoordinates d = Pi.single (sector (raw 1)) x ∧
      sector (raw 1) ≠ 0 ∧ scalar zeroLog ^ 3 ≠ 0 ∧
      sectorCoordinates ((CNOT.repeated (raw 6)).branch waitX d) = Pi.single 0 y ∧
      y.val ∉ ℂ ∙ x.val := by
  let x : code.codeSpace := ⟨css.cosetState 0, css.cosetState_mem_codeSpace css.C_Z.dual.zero_mem⟩
  let k := scalar zeroLog ^ 3
  let y : code.codeSpace := ⟨k • act (Pauli.ofX triple) x.val, code.codeSpace.smul_mem _
    (StabCode.toMatrix_mulVec_mem_codeSpace normalizes x.property)⟩
  have hk : k ≠ 0 := pow_ne_zero _ CNOT.zero_record_nonzero
  refine ⟨x, y, _, coordinates_insert _ x, by decide, hk, ?_, ?_⟩
  · rw [physical_logical_X]
    have h0 : representative 0 = 1 := by decide
    simpa only [h0, act, map_one, one_mulVec] using coordinates_insert 0 y
  · rintro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have val := congrFun ha triple
    change (a • css.cosetState 0) triple =
      (k • (Pauli.toMatrix (Pauli.ofX triple) *ᵥ css.cosetState 0)) triple at val
    rw [css.toMatrix_ofX_mulVec_cosetState] at val
    exact hk (by simpa [CSSCode.cosetState, triple_outside, css] using val.symm)

end Steane713.Syndrome.DecoderBoundary
