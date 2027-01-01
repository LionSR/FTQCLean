/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.Sectors
import FTQCLean.FT.Threshold.Steane.Factory.Circuit

/-!
# A faulty scheduled Steane syndrome round on a translated code state

Once an ideal round has selected a syndrome, the next round may report anything.
On each raw transcript its back-action differs from the incoming translated code
state by an operator in the span of one-site errors. The incoming translation can
have arbitrary weight and the bit check precedes the phase check.
-/

open Matrix Finset Steane713.Ancilla
open QuantumCircuit FTQCLean.Semantics
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome

theorem act_mul (P Q : Pauli Wire) (d : Ket) : act (P * Q) d = act P (act Q d) := by
  rw [act, map_mul, ← Matrix.mulVec_mulVec]

private theorem relative_mem (P Q : Pauli Wire) (d : Ket) (h : (P * Q⁻¹).weight ≤ 1) :
    act P d ∈ errorSpan (act Q d) := by
  simpa only [← act_mul, inv_mul_cancel_right] using act_mem h (act Q d)

theorem report_eigen (a : Axis) (t m : Word) (P : Pauli Wire) {ψ : Ket}
    (hψ : ψ ∈ code.codeSpace) :
    idealCheck a t m (act P ψ) =
      (if report m = report (component a P.x P.z) then zeroKet t * (1/4) else 0) • act P ψ := by
  rw [act_normal, map_smul, smul_comm]
  refine congrArg (Complex.I ^ P.phase.val • ·) ?_
  change zeroKet t • branch a m (act (xz P.x P.z) ψ) (ancilla a) = _
  rw [ideal_record _ _ _ _ hψ]
  split_ifs <;> simp [smul_smul]

/-- An ideal check cannot spread an error relative to a pre-existing Pauli translation. -/
theorem idealCheck_shifted (a : Axis) (t m : Word) (P : Pauli Wire) {ψ d : Ket}
    (hψ : ψ ∈ code.codeSpace) (hd : d ∈ errorSpan (act P ψ)) :
    idealCheck a t m d ∈ errorSpan (act P ψ) := by
  apply map_errorSpan _ hd
  intro x z hw
  rw [← act_mul, report_eigen _ _ _ _ hψ, act_mul]
  exact (errorSpan _).smul_mem _ (act_mem hw _)

private theorem ancilla_shifted (a : Axis) (m x z : Word) {ψ v : Ket}
    (hψ : ψ ∈ code.codeSpace) (hv : v ∈ errorSpan (ancilla a)) :
    branch a m (act (xz x z) ψ) v ∈ errorSpan (act (xz x z) ψ) := by
  apply map_errorSpan (L := ancMap a m (act (xz x z) ψ)) _ hv
  intro u w hw
  rw [ancMap_apply, branch, propagated a hψ]
  cases a <;> simp only [cells_product, measure_product]
  all_goals
    apply (errorSpan _).smul_mem
    apply relative_mem
    apply le_trans _ hw
    simp only [GenPauli.weight_eq_card_support]
    apply Finset.card_le_card
    intro j hj
    simp only [GenPauli.mem_support, xz, GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x,
      GenPauli.inv_z, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofZ_x, GenPauli.ofZ_z,
      add_zero, zero_add, Pi.add_apply, Pi.neg_apply] at *
    contrapose! hj
    simp_all [F2.add_self]

private theorem pair_shifted (a : Axis) (m x z : Word) (i : Wire) (F : Matrix Cell Cell ℂ)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    afterPair a m i F (act (xz x z) ψ) (ancilla a) ∈ errorSpan (act (xz x z) ψ) := by
  have hgate := propagated a hψ x z 0 0
  simp only [xz, GenPauli.ofX_zero, GenPauli.ofZ_zero, one_mul, mul_one, act, map_one,
    Matrix.one_mulVec, add_zero, zero_add] at hgate
  rw [afterPair, hgate]
  cases a <;> simp only [cells_product, measure]
  all_goals
    apply (errorSpan _).sum_mem
    intro y _
    apply (errorSpan _).smul_mem
    obtain ⟨K, hs, hh⟩ := read_pair_product _ i F y
    rw [hh]
    exact local_act_mem hs _

/-- At the active factory address the native QICLean circuit yields precisely the
candidate consumed by the syndrome circuit, including its fixed raw amplitude. -/
theorem factory_candidate (l : Ancilla.Location) (F : l.Error) (r : Word) :
    let a := Attempt.faulty l F
    ((QIC.factory a).kraus KrausGate.ev (QIC.path a r)).col (fun _ => ()) = faultBranch r l F := by
  dsimp only
  rw [QIC.factory_kraus, QIC.record_path]
  rfl

private theorem faulty_shifted (a : Axis) {t : Word} (ht : accepts t = true)
    (m x z : Word) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) (l : FaultSite) (F : l.Error) :
    faulty a t m (act (xz x z) ψ) l F ∈ errorSpan (act (xz x z) ψ) := by
  cases l with
  | factory l =>
    apply ancilla_shifted _ _ _ _ hψ (basis_fault _ ?_)
    rw [← factory_candidate l F t]
    apply QIC.accepted_fault
    rwa [QIC.record_path]
  | dataWait _ i =>
    exact idealCheck_shifted a t m _ hψ (local_act_mem F.property _)
  | conversion b i =>
    cases b
    · exact idealCheck_shifted a t m _ hψ (local_act_mem F.property _)
    · exact (errorSpan _).smul_mem _ (ancilla_shifted _ _ _ _ hψ (local_act_mem F.property _))
  | coupling i => exact (errorSpan _).smul_mem _ (pair_shifted _ _ _ _ _ _ hψ)
  | readout b i => cases b <;> exact (errorSpan _).smul_mem _ (pair_shifted _ _ _ _ _ _ hψ)

/-- An erroneous bit check may change the data before the subsequent ideal phase
check. Neither reported syndrome is constrained by this support bound. -/
theorem round_shifted (q : Round) {r : RoundRecord} (hr : r.Accepted) (x z : Word)
    {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    q.run r (act (xz x z) ψ) ∈ errorSpan (act (xz x z) ψ) := by
  cases q with
  | ideal =>
    rw [Round.run, perfect, LinearMap.comp_apply]
    exact idealCheck_shifted .phase r.phaseFactory r.phaseRaw (xz x z) hψ
      (idealCheck_shifted .bit r.bitFactory r.bitRaw (xz x z) hψ (self_mem _))
  | bitFault l F =>
    exact idealCheck_shifted .phase r.phaseFactory r.phaseRaw (xz x z) hψ
      (faulty_shifted .bit hr.1 r.bitRaw x z hψ l F)
  | phaseFault l F =>
    rw [Round.run, report_eigen _ _ _ _ hψ, faulty_smul]
    exact (errorSpan _).smul_mem _ (faulty_shifted _ hr.2 _ x z hψ l F)

open Layout in
/-- Every fixed scheduled round branch, including exhausted factory transcripts. -/
theorem scheduled_shifted (p : RoundFault) (r : Log) (x z : Word) {ψ : Ket}
    (hψ : ψ ∈ code.codeSpace) :
    p.run r (act (xz x z) ψ) ∈ errorSpan (act (xz x z) ψ) := by
  by_cases h : p.run r (act (xz x z) ψ) = 0
  · rw [h]; exact (errorSpan _).zero_mem
  have hr := p.accepted_of_nonzero r h
  rw [p.refines]
  exact (errorSpan _).smul_mem _ (round_shifted _ hr x z hψ)

end Steane713.Syndrome
