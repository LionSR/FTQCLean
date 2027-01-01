/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Hadamard
import FTQCLean.FT.Surface.Syndrome.Pauli

/-!
# Local trace preservation in the extraction circuit

Identify the local two-wire gate with the Clifford library CNOT.
Check each preparation, destructive readout, Hadamard and wait on
its own Hilbert space before using the parallel layer theorem.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

theorem wire_tp (a : F2 × F2) : (KrausFamily.single (wirePauli a)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, wirePauli, Matrix.of_apply,
    star_pow, star_neg, star_one, apply_ite (star : ℂ → ℂ), star_zero,
    ite_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have h (n : ℕ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp [Matrix.one_apply, ← pow_add, ← two_mul, pow_mul, h, eq_comm]

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

private theorem wait_tp : (KrausFamily.single (1 : Matrix F2 F2 ℂ)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  simp

private theorem zero_tp :
    (KrausFamily.single (Matrix.of fun a _ => if a = 0 then 1 else 0 : Matrix F2 Unit ℂ)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext i j
  simp [Matrix.mul_apply]

private theorem bit_tp :
    (⟨F2, fun b => Matrix.of fun _ a => if b = a then 1 else 0⟩ : KrausFamily F2 Unit).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext i j
  simp [KrausFamily.effect, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]

private theorem hadamard_tp : (KrausFamily.single Qubit.hadamard).IsTP := by
  have h := Matrix.mem_unitaryGroup_iff'.mp (Clifford.hadamard_mem_unitaryGroup ())
  rw [Matrix.star_eq_conjTranspose, Clifford.hadamard, Qubit.onSite_conjTranspose,
    Qubit.onSite_mul, ← Qubit.onSite_one ()] at h
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  ext i j
  simpa [Qubit.onSite, Matrix.piKron_apply] using
    congrArg (fun M : Matrix (Unit → F2) (Unit → F2) ℂ => M (fun _ => i) (fun _ => j)) h

variable (S : Scan P C)

theorem gate_eq_cnot (t : Color) (b : (S.stage t).cells) :
    let j : ↥(S.footprint b.val) := ⟨.inl b.val.val.1, by simp [footprint]⟩
    let q : ↥(S.footprint b.val) := ⟨.inr b.val.val.2, by simp [footprint]⟩
    (S.stage t).gate b = KrausFamily.single (Clifford.cnot q j) := by
  intro j q
  have h : q ≠ j := fun k => Sum.inr_ne_inl (congrArg Subtype.val k)
  change KrausFamily.single (fun y x : ↥(S.footprint b.val) → F2 =>
    if y j = x j + x q ∧ y q = x q then 1 else 0) = _
  congr 1
  ext y x
  have e : y j = x j + x q ∧ y q = x q ↔ y = Function.update x j (x j + x q) := by
    constructor
    · rintro ⟨a, d⟩
      funext w
      have k : w = j ∨ w = q := by
        exact Or.imp Subtype.ext Subtype.ext (by simpa [j, q, footprint] using w.property)
      rcases k with rfl|rfl
      · simp [a]
      · simp [h, d]
    · rintro rfl
      simp [h]
  simp only [Clifford.cnot, Matrix.of_apply, e]

theorem stage_tp (t : Color) : (S.stage t).Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b => ?_, fun _ => wait_tp⟩
  rw [Layer.gateFamily_krausGate, S.gate_eq_cnot]
  exact (KrausFamily.isUnitary_single (Clifford.cnot_mem_unitaryGroup
    (fun e => Sum.inr_ne_inl (congrArg Subtype.val e)))).isTP

theorem prepare_tp : S.prepare.Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b => (notMem_empty _ b.property).elim, ?_⟩
  rintro ⟨c|q, _⟩
  · exact zero_tp
  · exact wait_tp

theorem readout_tp : S.readout.Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b => (notMem_empty _ b.property).elim, ?_⟩
  rintro ⟨c|q, _⟩
  · exact bit_tp
  · exact wait_tp

theorem prepareX_tp : S.prepareX.Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b => (notMem_empty _ b.property).elim, ?_⟩
  rintro ⟨c|q, _⟩
  · exact zero_tp
  · exact hadamard_tp

theorem readoutX_tp : S.readoutX.Forall KrausGate.ev KrausFamily.IsTP := by
  refine ⟨fun b => (notMem_empty _ b.property).elim, ?_⟩
  rintro ⟨c|q, _⟩
  · exact bit_tp
  · exact hadamard_tp

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
