/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTCNOTBorn

/-!
# Deterministic detectors of transversal CNOT circuits

The detectors of the two sectors of a transversal CNOT circuit (`AFT.CNOTCircuit.detP`) vanish on
every fault-free record of positive Born-rule probability (`AFT.CNOTCircuit.detOK`), for a CSS code
(`HX HZᵀ = 0`). For every detector we exhibit a stabilizer of the input `|0…0⟩` that is carried
through the circuit, multiplied by the measured operators of the labels in the detector, to the
identity (`AFT.LOp.lpar_dotProduct_eq_of_fwd`).

The carried operator of an `X`-sector detector is `Z`-type throughout, `Z^{K HZ}` for a block
matrix `K` of check coefficients; a round of `Z` checks adds the coefficients of the detector in
that round, a CNOT layer multiplies `K` by the `Z`-sector layer matrix, and the `X` checks
commute with it because the code is CSS. The coefficients of the detector at time `t` make `K`
equal to its unit matrix exactly at time `t` (`AFT.CNOTCircuit.KX_cX`). The `Z` sector is the
mirror image with `X`-type operators, created by the Hadamards of the `|+⟩` blocks.
-/

open Matrix Pauli Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι] [Fintype Lbl] [DecidableEq Lbl]

theorem mem_lbls_of_meas {ops : List (LOp ι Mech Lbl)} {ℓ : Lbl} {P : Pauli ι}
    (h : meas ℓ P ∈ ops) : ℓ ∈ lbls ops := by
  induction ops with
  | nil => simp at h
  | cons op ops ih =>
    rcases List.mem_cons.1 h with h' | h'
    · subst h'; simp [lbls]
    · have := ih h'
      cases op <;> simp [lbls, this]

/-- An operator commuting with the measured operators is carried unchanged past labels outside
the parity. -/
theorem fwd_fix (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (R : Pauli ι)
    (hg : ∀ op ∈ ops, NoGate op) (hc : ∀ ℓ ∈ lbls ops, c ℓ = 0)
    (hR : ∀ ℓ P, meas ℓ P ∈ ops → Commute R P) : FwdOK c ops R ∧ fwdR c ops R = R := by
  have := fwd_of_inv c {R} ops (fun op hop => ?_) R rfl
  · exact ⟨this.1, this.2⟩
  · cases op with
    | gate g => exact absurd (hg _ hop) id
    | fault μ E => trivial
    | meas ℓ P =>
      intro R' hR'
      rw [Set.mem_singleton_iff.1 hR']
      exact ⟨hR ℓ P hop, by simp [hc ℓ (mem_lbls_of_meas hop)]⟩

/-- Without gates, a `Z`-type operator is carried past `Z`-type measurements to the `Z`-type
operator of the sum. -/
theorem fwd_measZ (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (hP : ∀ ℓ P, meas ℓ P ∈ ops → P = GenPauli.ofZ P.z) (r : ι → F2) :
    FwdOK c ops (GenPauli.ofZ r) ∧
      fwdR c ops (GenPauli.ofZ r) = GenPauli.ofZ (r + zacc c ops) := by
  refine ⟨(fwd_of_inv c (Set.range GenPauli.ofZ) ops (fun op hop => ?_) _ ⟨r, rfl⟩).1,
    fwdR_ofZ c ops hg (fun ℓ P h _ => hP ℓ P h) r⟩
  cases op with
  | gate g => exact absurd (hg _ hop) id
  | fault μ E => trivial
  | meas ℓ P =>
    rintro _ ⟨w, rfl⟩
    rw [hP ℓ P hop]
    refine ⟨commute_ofZ_ofZ _ _, ?_⟩
    split_ifs
    · exact ⟨w + P.z, GenPauli.ofZ_add _ _⟩
    · exact ⟨w, rfl⟩

/-- Without gates, an `X`-type operator is carried past `X`-type measurements to the `X`-type
operator of the sum. -/
theorem fwd_measX (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (hP : ∀ ℓ P, meas ℓ P ∈ ops → P = GenPauli.ofX P.x) (r : ι → F2) :
    FwdOK c ops (GenPauli.ofX r) ∧
      fwdR c ops (GenPauli.ofX r) = GenPauli.ofX (r + xacc c ops) := by
  refine ⟨(fwd_of_inv c (Set.range GenPauli.ofX) ops (fun op hop => ?_) _ ⟨r, rfl⟩).1,
    fwdR_ofX c ops hg (fun ℓ P h _ => hP ℓ P h) r⟩
  cases op with
  | gate g => exact absurd (hg _ hop) id
  | fault μ E => trivial
  | meas ℓ P =>
    rintro _ ⟨w, rfl⟩
    rw [hP ℓ P hop]
    refine ⟨commute_ofX_ofX _ _, ?_⟩
    split_ifs
    · exact ⟨w + P.x, GenPauli.ofX_add _ _⟩
    · exact ⟨w, rfl⟩

theorem noGate_trips {α : Type*} {L : List α} {f : α → Lbl × Pauli ι × Mech × Pauli ι}
    (op : LOp ι Mech Lbl) (h : op ∈ trips L f) : NoGate op := by
  obtain ⟨a, -, rfl | rfl⟩ := mem_trips h <;> trivial

theorem noGate_faults {α : Type*} {L : List α} {f : α → Mech × Pauli ι}
    (op : LOp ι Mech Lbl) (h : op ∈ faults L f) : NoGate op := by
  obtain ⟨a, -, rfl⟩ := mem_faults h; trivial

theorem noGate_meass {α : Type*} {L : List α} {f : α → Lbl × Pauli ι}
    (op : LOp ι Mech Lbl) (h : op ∈ meass L f) : NoGate op := by
  obtain ⟨a, -, rfl⟩ := mem_meass h; trivial

theorem meas_mem_trips {α : Type*} {L : List α} {f : α → Lbl × Pauli ι × Mech × Pauli ι}
    {ℓ : Lbl} {P : Pauli ι} (h : meas ℓ P ∈ trips L f) : ∃ a ∈ L, ℓ = (f a).1 ∧ P = (f a).2.1 := by
  obtain ⟨a, ha, h | h⟩ := mem_trips h
  · cases h
  · cases h; exact ⟨a, ha, rfl, rfl⟩

end LOp

end AFT
