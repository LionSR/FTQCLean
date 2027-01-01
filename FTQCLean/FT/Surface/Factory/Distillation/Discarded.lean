/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Occurrence
import FTQCLean.FT.Surface.Factory.Distillation.Sector

/-!
# Mass of the discarded logical state on the original private tape

A terminal code pass leaves a physical patch in the code space. We
map it isometrically to its two logical coordinates and embed these
in the observed X syndrome sector of QRM15. A failed terminal code
test has no encoded qubit. On that event only its norm is retained
in one coordinate. The physical draw still carries the full tape and
this event is charged to a failed operation.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

variable {m : ℕ}

theorem decoded_mass (m : ℕ) (v : F2 → ℂ) : mass (decodedKet m v) = mass v := by
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, decodedKet, star_sum, sum_dotProduct]
  refine sum_congr rfl fun t _ => ?_
  simp only [dotProduct_sum, star_smul, smul_dotProduct, dotProduct_smul,
    LogicalBlock.star_ket_dotProduct, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte, Pi.star_apply]
  exact mul_comm _ _

theorem sector_mass (y : Four) (v : F2 → ℂ) :
    mass ((sector y)ᴴ *ᵥ v) = mass v := by
  apply Complex.ofReal_injective
  rw [mass_complex, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.conjTranspose_conjTranspose, back]

namespace Occurrence

variable (o : Occurrence m)

noncomputable def terminalVec := testOp m o.passedTest *ᵥ o.vec

theorem weight_eq : (Hold.check o.device o.held).weight o.tape = mass o.terminalVec := by
  let K := (raw o.device o.child).bind fun _ => test m
  let r : K.Tape := o.tape
  change mass (K.run (encode m prep) r) = _
  unfold K at r ⊢
  rw [Process.run_bind]
  rfl

noncomputable def coordinates : F2 → ℂ :=
  if o.passedTest then scale m • (readout m *ᵥ o.terminalVec)
  else (Real.sqrt (mass o.terminalVec) : ℂ) • Pi.single 0 1

noncomputable def junk := (sector o.syndrome)ᴴ *ᵥ o.coordinates

theorem on_pass (h : o.passedTest = true) : decodedKet m o.coordinates = o.terminalVec := by
  have enc : o.terminalVec ∈ (surfaceCode m).toStabCode.codeSpace := by
    rw [terminalVec, h]
    exact Submodule.projMatrix_mulVec_mem _ _
  rw [coordinates, ite_eq_left h, decoded_smul, ← enc_eq, reconstruct enc]

theorem junk_mass : mass o.junk = (Hold.check o.device o.held).weight o.tape := by
  rw [o.weight_eq, junk, sector_mass]
  cases h : o.passedTest with
  | true => exact (decoded_mass m o.coordinates).symm.trans (congrArg mass (o.on_pass h))
  | false =>
    rw [coordinates, h]
    simp only [Bool.false_eq_true, ↓reduceIte, mass_smul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (mass_nonneg _)]
    simp [mass, Pi.single_apply]

theorem junk_ne : o.junk ≠ 0 :=
  mt (mass_eq_zero_iff _).mpr (by rw [o.junk_mass]; exact o.live.ne')

theorem test_failure (bad : o.passedTest = false) : ∃ i, (o.device i).Bad := by
  by_contra clear
  have ok : ∀ i, ¬ (o.device i).Bad := fun i h => clear ⟨i, h⟩
  obtain ⟨_, f, c, _, _, eq⟩ := raw_branch ok o.child o.record
  have live := o.positive
  rw [bad, vec, eq, test_kill (Submodule.smul_mem _ _ (decoded_mem _ _))] at live
  exact live rfl

/-- On a fault-free node the represented register is the actual syndrome
projection of the pre-projection state, up to the branch scalar. -/
theorem junk_eq (h : o.Clear) (hn : o.syndrome ≠ 0) :
    ∃ c : ℂ, o.junk = c • (rejection o.syndrome *ᵥ (preProj (1 + o.parity) *ᵥ o.input)) := by
  obtain ⟨c, hc⟩ := o.run_eq h
  have hv : o.terminalVec = o.vec := by rw [terminalVec, o.pass h, test_fix (o.encoded h)]
  refine ⟨scale m * c, ?_⟩
  rw [junk, coordinates, ite_eq_left (o.pass h), hv, hc, rejection, ite_eq_right hn,
    ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_smul, readout_exact, smul_smul, projected]

end Occurrence

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
