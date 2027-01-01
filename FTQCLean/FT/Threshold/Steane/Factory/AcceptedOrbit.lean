/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.Representative

/-! # Sharpening the native one-fault span theorem for Pauli paths

For the stabilizer of the known zero ket, distinct syndrome sectors are
orthogonal. A single Pauli orbit vector in the one-error span must share
a sector with one of its weight-one generators. Its scalar discrepancy is
a Pauli phase, so the replacement preserves the branch amplitude exactly.
-/

open scoped ComplexOrder
open Finset Matrix QuantumCircuit Steane713.Syndrome

namespace Steane713.Ancilla.FactoryHistory

private abbrev known := (Gadget.steaneZeroCSS css).toStabCode

private theorem zero_ne : zeroKet ≠ 0 := by
  intro eq
  have row := congrFun eq 0
  simp [zeroKet_apply,scale_ne_zero] at row

private theorem orbit_ne (P : Pauli Wire) : act P zeroKet ≠ 0 := by
  intro gone
  apply zero_ne
  have eq := congrArg (act P⁻¹) gone
  rw [← act_mul,inv_mul_cancel] at eq
  simpa only [act,map_one,one_mulVec,mulVec_zero] using eq

private theorem same_sector {P : Pauli Wire} (mem : act P zeroKet ∈ oneError) :
    ∃ Q : Pauli Wire, Q.weight ≤ 1 ∧ Q⁻¹ * P ∈ known.normalizer := by
  obtain ⟨M,basis⟩ := known.exists_isBasis
  have ket : zeroKet ∈ known.codeSpace :=
    known.codeSpace.smul_mem scale (Gadget.steaneZeroState_mem_zeroCodeSpace css)
  have sector (A : Pauli Wire) : act A zeroKet ∈ Pauli.syndromeSpace M (Pauli.syndrome M A) := by
    rw [basis.isGeneratedBy.syndromeSpace_syndrome, StabCode.codeSpace_conj]
    exact Submodule.mem_map_of_mem ket
  by_contra! miss
  have kills (x : Ket) (hx : x ∈ oneError) : star (act P zeroKet) ⬝ᵥ x = 0 := by
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨Q,small,rfl⟩ := hv
      have ne : Pauli.syndrome M P ≠ Pauli.syndrome M Q := fun eq =>
        miss Q small (basis.isGeneratedBy.syndrome_eq_iff.mp eq.symm)
      exact Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace
        basis.isGeneratedBy.isHermitian ne (sector P) (sector Q)
    | zero => exact dotProduct_zero _
    | add x y _ _ hx hy => simp only [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => simp only [dotProduct_smul, hx, smul_zero]
  exact orbit_ne P (dotProduct_star_self_eq_zero.mp (kills _ mem))

theorem oneError_representative {P : Pauli Wire} (mem : act P zeroKet ∈ oneError) :
    ∃ Q : Pauli Wire, Q.weight ≤ 1 ∧ act Q zeroKet = act P zeroKet := by
  obtain ⟨Q,small,norm⟩ := same_sector mem
  let D := Q⁻¹ * P
  have components : D.x ∈ S ∧ D.z ∈ Hamming743.code := by
    simpa [D,Gadget.steaneZeroCSS, css, CSSCode.ofWeaklySelfDual, LinearCode.dual_dual] using
      CSSCode.mem_normalizer_toStabCode.mp norm
  have split : D = Pauli.scalar D.phase * (Pauli.ofX D.x * Pauli.ofZ D.z) := by ext <;> simp
  refine ⟨Q * Pauli.scalar D.phase, ?_, ?_⟩
  · simpa only [GenPauli.weight_eq_card_support, GenPauli.support_def, GenPauli.toSymp_mul,
      GenPauli.toSymp_scalar, add_zero] using small
  · calc act (Q * Pauli.scalar D.phase) zeroKet =
          act (Q * (Pauli.scalar D.phase * (Pauli.ofX D.x * Pauli.ofZ D.z))) zeroKet := by
            simp only [act_mul, z_fixes components.2, x_fixes components.1]
      _ = act P zeroKet := by rw [← split, show Q * D = P by simp [D]]

/-- Apply the existing QICLean theorem to a nonzero scalar multiple of a
Pauli orbit vector. The phase is absorbed into the representative itself. -/
theorem qic_accepted_representative (l : Location) (F : l.Error)
    (p : (QIC.factory (.faulty l F)).Index) (ok : accepts (QIC.record (.faulty l F) p) = true)
    {c : ℂ} (nz : c ≠ 0) (P : Pauli Wire)
    (row : ((QIC.factory (.faulty l F)).kraus KrausGate.ev p).col (fun _ => ()) =
      c • act P zeroKet) :
    ∃ Q : Pauli Wire, Q.weight ≤ 1 ∧ ((QIC.factory (.faulty l F)).kraus KrausGate.ev p).col
      (fun _ => ()) = c • act Q zeroKet := by
  have mem := QIC.accepted_fault l F p ok
  rw [row] at mem
  obtain ⟨Q,small,eq⟩ := oneError_representative ((oneError.smul_mem_iff nz).mp mem)
  exact ⟨Q,small,by rw [row,eq]⟩

end Steane713.Ancilla.FactoryHistory
