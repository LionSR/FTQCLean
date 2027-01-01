/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.SpacetimePauli

/-!
# Physical correction from two repeated toric check families

Fit a complete weighted fault history to each detector block, using the dual torus for
the plaquette block. Reassemble both fits in physical qubit coordinates. The optimization
is per binary sector; a physical Y fault belongs to both binary supports.
-/

namespace Toric.Spacetime.PauliRun

variable {L T : ℕ}

/-- Per-fault costs for a data component and for its check family's readout. -/
structure Weights where
  data : ℕ
  readout : ℕ

/-- Combine two binary histories in physical coordinates; use canonical phase for each interval. -/
def assemble (z x : History L T) : PauliRun L T where
  data t := Pauli.ofSymp (Symp.mk (x.data t) (z.data t))
  readout t := Sum.elim (z.readout t) (x.readout t)

@[simp] theorem starHistory_assemble (z x : History L T) : (assemble z x).starHistory = z := rfl

@[simp] theorem faceHistory_assemble (z x : History L T) : (assemble z x).faceHistory = x := rfl

private def starBlock (d : Fin (T + 1) → Site L ⊕ Site L → F2) (t : Fin (T + 1)) (v : Site L) :=
  d t (.inl v)

private def dualBlock (d : Fin (T + 1) → Site L ⊕ Site L → F2) (t : Fin (T + 1)) (v : Site L) :=
  d t (.inr v.swap)

/-- Decode both detector blocks and return a history in physical Pauli and readout coordinates. -/
def decodeJoint (zW xW : Weights) (d : Fin (T + 1) → Site L ⊕ Site L → F2) :
    Option (PauliRun L T) := do
  let z ← decode zW.data zW.readout (starBlock d)
  let x ← decode xW.data xW.readout (dualBlock d)
  return assemble z (dualHistory x)

/-- The weighted sum of data and readout costs in each sector is minimal among all
physical Pauli histories having the same joint detector record. -/
theorem decodeJoint_spec (hL : 2 ≤ L) {zW xW : Weights} {c : PauliRun L T}
    {d : Fin (T + 1) → Site L ⊕ Site L → F2} (hc : decodeJoint zW xW d = some c) :
    c.detectors = d ∧ ∀ f : PauliRun L T, f.detectors = d →
      cost zW.data zW.readout c.starHistory ≤ cost zW.data zW.readout f.starHistory ∧
      cost xW.data xW.readout c.faceHistory ≤ cost xW.data xW.readout f.faceHistory := by
  cases hz : decode zW.data zW.readout (starBlock d) with
  | none => simp [decodeJoint, hz] at hc
  | some z =>
    cases hx : decode xW.data xW.readout (dualBlock d) with
    | none => simp [decodeJoint, hz, hx] at hc
    | some x =>
      have he : assemble z (dualHistory x) = c := by simpa [decodeJoint, hz, hx] using hc
      subst c
      obtain ⟨bs, zs⟩ := decode_spec hL hz
      obtain ⟨bf, xs⟩ := decode_spec hL hx
      constructor
      · funext t p
        cases p <;> simp [detectors, bs, bf, starBlock, dualBlock]
      · rintro f rfl
        exact ⟨zs f.starHistory rfl, by
          simpa only [faceHistory_assemble, cost_dualHistory] using
            xs (dualHistory f.faceHistory) rfl⟩

/-- A return value exists exactly when both detector blocks can be realized by one Pauli run. -/
theorem decodeJoint_isSome_iff (hL : 2 ≤ L) (zW xW : Weights)
    (d : Fin (T + 1) → Site L ⊕ Site L → F2) :
    (decodeJoint zW xW d).isSome ↔ ∃ f : PauliRun L T, f.detectors = d := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c, (decodeJoint_spec hL hc).1⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
      ((decode_isSome_iff hL zW.data zW.readout (starBlock f.detectors)).mpr ⟨f.starHistory, rfl⟩)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
      ((decode_isSome_iff hL xW.data xW.readout (dualBlock f.detectors)).mpr
        ⟨dualHistory f.faceHistory, rfl⟩)
    simp [decodeJoint, hz, hx]

/-- The fitted final physical Pauli corrects the chronological product of faults up to
phase whenever each true sector cost is strictly below its weighted half-distance. -/
theorem decodeJoint_recovers (hL : 2 ≤ L) (zW xW : Weights) (f : PauliRun L T)
    (hz : 2 * cost zW.data zW.readout f.starHistory < zW.data * L)
    (hx : 2 * cost xW.data xW.readout f.faceHistory < xW.data * L) :
    ∃ c, decodeJoint zW xW f.detectors = some c ∧
      ∃ a : ZMod 4, GenPauli.scalar a * (c.finalError * f.finalError) ∈
        (toricCode L hL).toStabCode := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    ((decodeJoint_isSome_iff hL zW xW _).mpr ⟨f, rfl⟩)
  obtain ⟨hd, hm⟩ := decodeJoint_spec hL hc
  obtain ⟨wz, wx⟩ := hm f rfl
  refine ⟨c, hc, StabCode.toSymp_mem_hat_iff.mp (CSSCode.mem_hat_toStabCode.mpr ?_)⟩
  change c.finalError.x + f.finalError.x ∈ _ ∧ c.finalError.z + f.finalError.z ∈ _
  simp only [finalError_x, finalError_z]
  constructor
  · rw [mem_xStabilizers_iff_dual]
    change dualChain (project c.faceHistory) + dualChain (project f.faceHistory) ∈ _
    rw [← project_dualHistory, ← project_dualHistory]
    apply recovers_of_cost_sum_lt hL (congrArg dualBlock hd) (spatial := xW.data)
      (temporal := xW.readout)
    simp only [cost_dualHistory]
    omega
  · exact recovers_of_cost_sum_lt hL (congrArg starBlock hd) (spatial := zW.data)
      (temporal := zW.readout) (by omega)

end Toric.Spacetime.PauliRun
