/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneWaitClock

/-!
# The complete three-round instrument with data-changing waits

The six observed Pauli words can differ. Their actual syndrome reports determine
the frame. Each surviving transcript has this same signed output Pauli, while its
complex weight contains every factory, extraction and discarded-candidate record.
-/

open Matrix Finset Steane713.Ancilla
open Steane713.Syndrome.Layout Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.HadamardRect Steane713.Syndrome.PauliHistory

namespace Steane713.Syndrome.WaitHistory

abbrev Round := Axis → Half
abbrev EC := Position → Round

def Round.words (h : Round) (P : Pauli Wire) : Label :=
  (((h .bit).seen P).x, ((h .phase).seen ((h .bit).out P)).z)

def Round.out (h : Round) (P : Pauli Wire) := (h .phase).out ((h .bit).out P)

noncomputable def Round.amp (h : Round) (P : Pauli Wire) (r : RoundRaw) : ℂ :=
  (h .bit).amp .bit P r.1 * (h .phase).amp .phase ((h .bit).out P) r.2

noncomputable def Round.branch (h : Round) (r : RoundRaw) : CNOT.EndBlock :=
  ((h .phase).branch .phase r.2).comp ((h .bit).branch .bit r.1)

theorem Round.transfer (h : Round) (r : RoundRaw) (P : Pauli Wire) {d : Ket}
    (hd : d ∈ code.codeSpace) : h.branch r (act P d) = h.amp P r • act (h.out P) d := by
  simp only [Round.branch, LinearMap.comp_apply, half_transfer _ _ _ _ hd, map_smul, smul_smul]
  rfl

theorem Round.mass (h : Round) (P : Pauli Wire) : ∑ r, Complex.normSq (h.amp P r) = 1 :=
  product_mass _ _ (half_mass _ _) (half_mass _ _)

private theorem half_report {h : Half} {a : Axis} {P : Pauli Wire} {r : HalfRaw}
    (hn : h.amp a P r ≠ 0) : Syndrome.report r.2.2.1 = h.report a P := by
  by_contra hx
  exact hn (by simp [Half.amp, halfAmp, hx])

theorem Round.records {h : Round} {r : RoundRaw} {P : Pauli Wire} (nz : h.amp P r ≠ 0) :
    sector (roundLog r) = labelSector (h.words P) := by
  unfold Round.amp at nz
  have hb : (h .bit).amp .bit P r.1 ≠ 0 := left_ne_zero_of_mul nz
  have hz : (h .phase).amp .phase ((h .bit).out P) r.2 ≠ 0 := right_ne_zero_of_mul nz
  have bx := @half_report (h .bit) .bit P r.1 hb
  have bz := @half_report (h .phase) .phase ((h .bit).out P) r.2 hz
  simp only [sector, roundLog, halfRecord, Log.selected, RoundRecord.reports, labelSector,
    Round.words, Half.report, component] at bx bz ⊢
  exact Prod.ext bx bz

def EC.middleIn (h : EC) (P : Pauli Wire) := (h .first).out P
def EC.lastIn (h : EC) (P : Pauli Wire) := (h .middle).out (h.middleIn P)
def EC.beforeFrame (h : EC) (P : Pauli Wire) := (h .last).out (h.lastIn P)

/-- The two components can come from different instants within the chosen round. -/
def EC.picked (h : EC) (P : Pauli Wire) : Label :=
  let first := (h .first).words P
  let middle := (h .middle).words (h.middleIn P)
  if labelSector first = labelSector middle then middle else (h .last).words (h.lastIn P)

def EC.out (h : EC) (P : Pauli Wire) : Pauli Wire :=
  (representative (labelSector (h.picked P)))⁻¹ * h.beforeFrame P

noncomputable def EC.amp (h : EC) (P : Pauli Wire) (r : ECRaw) : ℂ :=
  (h .first).amp P r.1 * ((h .middle).amp (h.middleIn P) r.2.1 *
    (h .last).amp (h.lastIn P) r.2.2)

noncomputable def EC.branch (h : EC) (r : ECRaw) : CNOT.EndBlock :=
  (frame (chosen (roundLog r.1) (roundLog r.2.1) (roundLog r.2.2))).comp
    (((h .last).branch r.2.2).comp (((h .middle).branch r.2.1).comp ((h .first).branch r.1)))

theorem EC.transfer (h : EC) (r : ECRaw) (P : Pauli Wire) {d : Ket}
    (hd : d ∈ code.codeSpace) :
    h.branch r (act P d) = h.amp P r • act (h.out P) d := by
  simp only [EC.branch, LinearMap.comp_apply, Round.transfer _ _ _ hd, map_smul, smul_smul,
    mul_assoc]
  change h.amp P r • _ = _
  by_cases nz : h.amp P r = 0
  · rw [nz, zero_smul, zero_smul]
  · apply congrArg (h.amp P r • ·)
    unfold EC.amp at nz
    have u := Round.records (left_ne_zero_of_mul nz)
    have v := Round.records (left_ne_zero_of_mul (right_ne_zero_of_mul nz))
    have w := Round.records (right_ne_zero_of_mul (right_ne_zero_of_mul nz))
    have sel : chosen (roundLog r.1) (roundLog r.2.1) (roundLog r.2.2) =
        labelSector (h.picked P) := by
      rw [chosen, u, v, w, EC.picked]
      split <;> rfl
    rw [sel, EC.out, act_mul]
    rfl

set_option maxRecDepth 4000 in
theorem EC.mass (h : EC) (P : Pauli Wire) : ∑ r, Complex.normSq (h.amp P r) = 1 :=
  @product_mass RoundRaw (RoundRaw × RoundRaw) roundFintype
    (instFintypeProd RoundRaw RoundRaw) ((h .first).amp P)
    (fun t => (h .middle).amp (h.middleIn P) t.1 * (h .last).amp (h.lastIn P) t.2)
    ((h .first).mass P) (@product_mass RoundRaw RoundRaw roundFintype roundFintype
      ((h .middle).amp (h.middleIn P)) ((h .last).amp (h.lastIn P))
      ((h .middle).mass (h.middleIn P)) ((h .last).mass (h.lastIn P)))

end Steane713.Syndrome.WaitHistory
