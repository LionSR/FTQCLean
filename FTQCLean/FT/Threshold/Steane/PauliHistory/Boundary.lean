/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.FactoryCircuit
import FTQCLean.FT.Threshold.Steane.Syndrome.DecoderObstruction

/-!
# The physical boundary of the detector-only EC fault model

The raw instrument projects a general coherent input onto the sector specified
by its record. A Pauli acting on the data at the entrance changes both the
selected sector and its logical action. The last equation identifies this action
for an actual first-round data wait, a site outside the restricted history law.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.Layout
open Steane713.Syndrome.Layout.ThreeRound Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.PauliHistory

theorem ec_sector (f : ECLabel) (r : ECRaw) (s : Sector) (x : code.codeSpace) :
    ec f r (act (representative s) x.val) = ecAmp f s r • x.val := by
  let v : Label := (Hamming743.decoder s.1,Hamming743.decoder s.2)
  have sec : labelSector v = s := by simp [labelSector, v, report_decoder]
  have pv : pauli v = representative s := rfl
  have ps : syndromeOf (pauli v) = s := by simp [syndromeOf, pauli, xz, v, report_decoder]
  have rem : residual v = 1 := by rw [residual, ps, pv, inv_mul_cancel]
  simpa only [sec, rem, pv, act, map_one, one_mulVec] using ec_shift f r v x.property

/-- The complete fixed-record row on all 64 incoming sectors, prior to any trace. -/
theorem ec_coordinates (f : ECLabel) (r : ECRaw) (d : Ket) :
    let s := sector (roundLog r.1)
    ec f r d = ecAmp f s r • (sectorCoordinates d s).val := by
  dsimp only
  conv_lhs => rw [← assemble_coordinates d, assemble_apply, map_sum]
  simp_rw [ec_sector]
  apply sum_eq_single _
  · intro t _ ht
    have zero : roundAmp (f .first) t r.1 = 0 := by
      by_contra hn
      exact ht (amp_sector hn).symm
    simp [ecAmp, zero]
  · simp

/-- A fixed data Pauli before the EC can change the logical output for nonzero incoming
syndrome. Its full complex phase is part of the residual operator. -/
theorem entrance_pauli (f : ECLabel) (r : ECRaw) (P : Pauli Wire) (s : Sector)
    (x : code.codeSpace) :
    ec f r (act P (act (representative s) x.val)) =
      ecAmp f (syndromeOf (P * representative s)) r •
        act (DecoderBoundary.disturbance P s) x.val := by
  let Q := P * representative s
  let N := (representative (syndromeOf Q))⁻¹ * Q
  let y : code.codeSpace := ⟨act N x.val,
    StabCode.toMatrix_mulVec_mem_codeSpace (residual_normalizes Q) x.property⟩
  have split : act Q x.val = act (representative (syndromeOf Q)) y.val := by
    change _ = act _ (act N _)
    rw [← act_mul]
    simp [N]
  rw [← act_mul, split]
  exact ec_sector f r (syndromeOf Q) y

/-- At zero detector faults this hypothetical entrance operator is an existing physical
circuit branch whenever the Pauli is supported by the given first data-wait location. -/
theorem data_wait (r : ECRaw) (j : Wire) (M : Matrix F2 F2 ℂ) (P : Pauli Wire)
    (site : (onWire j M).val = Pauli.toMatrix P) (s : Sector) (x : code.codeSpace) :
    (transcript r).branch (DecoderBoundary.firstWait j M) (act (representative s) x.val) =
      ecAmp 0 (syndromeOf (P * representative s)) r •
        act (DecoderBoundary.disturbance P s) x.val := by
  rw [DecoderBoundary.wait_branch, site, ← ec_ideal]
  exact entrance_pauli 0 r P s x

end Steane713.Syndrome.PauliHistory
