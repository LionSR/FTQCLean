/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.HistoryReduction

/-! # Signed one-site representatives on a verified Steane zero block

Right multiplication by an X stabilizer and a Z stabilizer keeps the complete
ket, including its phase. A Hamming syndrome has a representative supported on
at most one wire. This is the Pauli specialization of the supported-state case
of the verified factory proof.
-/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.Extraction
open Steane713.Syndrome.HadamardRect

namespace Steane713.Ancilla.FactoryHistory

theorem x_fixes {u : Word} (mem : u ∈ S) : act (Pauli.ofX u) zeroKet = zeroKet := by
  funext x
  have row := measured_pauli .bit (Pauli.ofX u) zeroKet x
  change act (Pauli.ofX u) zeroKet x = coefficient (Pauli.ofX u) x * zeroKet (x-u) at row
  have iff : x-u ∈ S ↔ x ∈ S :=
    ⟨fun hx => by simpa using S.add_mem hx mem, fun hx => S.sub_mem hx mem⟩
  rw [row]
  simp only [coefficient, GenPauli.ofX_phase, ZMod.val_zero, pow_zero, GenPauli.ofX_z,
    zero_dotProduct, one_mul, zeroKet_apply]
  rw [propext iff]

theorem z_fixes {u : Word} (mem : u ∈ Hamming743.code) :
    act (Pauli.ofZ u) zeroKet = zeroKet := by
  funext x
  have row := measured_pauli .bit (Pauli.ofZ u) zeroKet x
  change act (Pauli.ofZ u) zeroKet x = coefficient (Pauli.ofZ u) x * zeroKet (x-0) at row
  rw [row]
  by_cases hx : x ∈ S
  · have hz := (LinearCode.mem_dual.mp hx) u mem
    simp [coefficient, hz]
  · simp [zeroKet_apply, hx]

def shortZ (P : Pauli Wire) :=
  P * Pauli.ofX P.x * Pauli.ofZ (Hamming743.decoder (report P.z) + P.z)

theorem shortZ_action (P : Pauli Wire) (hx : P.x ∈ S) :
    act (shortZ P) zeroKet = act P zeroKet := by
  have hz : Hamming743.decoder (report P.z) + P.z ∈ Hamming743.code :=
    (mem_translate _ _).mpr (report_decoder _)
  rw [shortZ, act_mul, z_fixes hz, act_mul, x_fixes hx]

theorem shortZ_weight (P : Pauli Wire) : (shortZ P).weight ≤ 1 := by
  let Z : Pauli Wire := Pauli.ofZ (Hamming743.decoder (report P.z))
  have sym : (shortZ P).toSymp = Z.toSymp := by
    funext j
    cases j with
    | inl j => change (shortZ P).x j = 0; simp [shortZ, CharTwo.add_self_eq_zero]
    | inr j =>
      change (shortZ P).z j = Hamming743.decoder (report P.z) j
      simp [shortZ, add_comm, add_left_comm, CharTwo.add_self_eq_zero]
  have bound : ∀ s : Report, (Pauli.ofZ (Hamming743.decoder s) : Pauli Wire).weight ≤ 1 := by
    decide +kernel
  change (shortZ P).toSymp.support.card ≤ 1
  rw [sym]
  exact bound (report P.z)

/-- Prefer the original frame if it is already small. Only a shift in the
dual code is removed from a candidate ket. Outside these cases retain the full frame. -/
def representativeOf (P : Pauli Wire) : Pauli Wire :=
  if P.weight ≤ 1 then P else if accepts P.x then shortZ P else P

theorem representative_action (P : Pauli Wire) :
    act (representativeOf P) zeroKet = act P zeroKet := by
  unfold representativeOf
  split
  · rfl
  split
  · exact shortZ_action _ ((accepts_iff _).mp ‹_›)
  · rfl

theorem representative_small {P : Pauli Wire} (h : P.weight ≤ 1 ∨ P.x ∈ S) :
    (representativeOf P).weight ≤ 1 := by
  unfold representativeOf
  split
  · assumption
  · rename_i large
    rw [ite_eq_left ((accepts_iff _).mpr (h.resolve_left large))]
    exact shortZ_weight _

end Steane713.Ancilla.FactoryHistory
