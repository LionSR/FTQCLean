/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeSchedule

/-!
# A probe-output Weyl insertion at a physical SUM cut

The prefix ends with the faulty interaction. A probe Weyl first phases
the current basis value by the positive character and then shifts it.
The subsequent native SUMs see the shifted control, while the probe's
terminal inverse Fourier reads the modified character.
-/

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat.Probe.Fault

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

/-- The physical probe Weyl in `X^e Z^z` order. -/
noncomputable def weyl (e z : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Qudit.permMatrix (Equiv.addRight e) *
    Matrix.diagonal fun a => QuditPauli.phaseChar p (z * a)

private theorem phase_unitary (z : ZMod p) :
    (Matrix.diagonal fun a : ZMod p => QuditPauli.phaseChar p (z * a)) ∈
      Matrix.unitaryGroup (ZMod p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, GenPauli.star_addChar, ← AddChar.map_add_eq_mul,
    neg_add_cancel, AddChar.map_zero_eq_one]

private theorem weyl_unitary (e z : ZMod p) : weyl p e z ∈ Matrix.unitaryGroup (ZMod p) ℂ :=
  mul_mem (Qudit.permMatrix_mem_unitaryGroup _) (phase_unitary p z)

/-- One onsite fault on the probe, with identity at every candidate site. -/
noncomputable def faultGate (e z : ZMod p) : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.onsite (fun s => if s = none then weyl p e z else 1) fun s => by
    split
    · exact weyl_unitary p e z
    · exact one_mem _

private theorem weyl_entry (e z r a : ZMod p) :
    weyl p e z r a = if r - e = a then QuditPauli.phaseChar p (z * a) else 0 := by
  rw [weyl, Matrix.mul_diagonal, Qudit.permMatrix_apply]
  change (if r = a + e then 1 else 0) * QuditPauli.phaseChar p (z * a) = _
  simp only [sub_eq_iff_eq_add, ite_mul, one_mul, zero_mul]

private theorem faultGate_entry (e z : ZMod p) (y x : Data I p) (r a : ZMod p) :
    (faultGate p e z).op (pack p y r) (pack p x a) = if y = x then weyl p e z r a else 0 := by
  rw [faultGate, UnitaryCircuit.op_onsite, piKronecker_apply, Fintype.prod_option]
  simp only [ite_true, Option.some_ne_none, ite_false, pack, Matrix.one_apply,
    Fintype.prod_boole, ← funext_iff]
  by_cases h : y = x <;> simp [h]

theorem faultGate_mulVec (e z : ZMod p) (ψ : Word I p → ℂ) (y : Data I p) (b : ZMod p) :
    ((faultGate p e z).op *ᵥ ψ) (pack p y b) =
      QuditPauli.phaseChar p (z * (b - e)) * ψ (pack p y (b - e)) := by
  rw [onProbe_mulVec p _ _ (faultGate_entry p e z)]
  simp only [weyl_entry, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The actual shared-probe schedule split immediately after the last
SUM of the prefix, with one fault inserted at the split. -/
noncomputable def faultCore (pre post : List I) (e z : ZMod p) :
    UnitaryCircuit (geometry I) (System I p) :=
  ((((seed p).comp (fanout p pre)).comp (faultGate p e z)).comp
    (fanout p post)).comp (seed p).adjoint

/-- Backwards permutation of the candidate output under a dit shift
propagated to the wires in `S`. -/
def unshift (S : Finset I) (e : ZMod p) (y : Data I p) : Data I p :=
  fun i => y i - if i ∈ S then e else 0

omit [Fintype I] in
private theorem prefix_suffix (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e a : ZMod p) (y : Data I p) :
    before p pre.toFinset
      (pack p (fun i => y i - if i ∈ post.toFinset then a + e else 0) a) =
      pack p (backShift p a (unshift p post.toFinset e y)) a := by
  funext s
  cases s with
  | none => rfl
  | some i =>
    by_cases hq : i ∈ post
    · have hp : i ∉ pre := fun hp => (List.nodup_append.mp hn).2.2 i hp i hq rfl
      simp [before, pack, backShift, unshift, hq, hp]
      ring
    · have hp : i ∈ pre := (List.mem_append.mp (ha i)).resolve_right hq
      simp [before, pack, backShift, unshift, hq, hp]

/-- Exact faulty core amplitude at arbitrary report and input. The
probe phase translates the report; the probe shift translates the
candidate on precisely the suffix wires. -/
theorem faultCore_mulVec (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p)
    (φ : Data I p → ℂ) (y : Data I p) (r : ZMod p) :
    ((faultCore p pre post e z).op *ᵥ zeroProbe p φ) (pack p y r) =
      QuditPauli.phaseChar p (-(r * e)) *
        ((core p (pre ++ post)).op *ᵥ zeroProbe p φ)
          (pack p (unshift p post.toFinset e y) (r - z)) := by
  rw [faultCore, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
    onProbe_mulVec p _ _ (unseed_entry p), UnitaryCircuit.op_comp,
    ← Matrix.mulVec_mulVec, fanout_mulVec p post (List.nodup_append.mp hn).2.1,
    core_mulVec p (pre ++ post) hn ha]
  rw [← Equiv.sum_comp (Equiv.addRight e), ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (weightedFourier p 1)ᴴ r (a + e) *
    ((((seed p).comp (fanout p pre)).comp (faultGate p e z)).op *ᵥ zeroProbe p φ)
      (pack p (fun i => y i - if i ∈ post.toFinset then a + e else 0) (a + e)) = _
  rw [UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec, faultGate_mulVec,
    add_sub_cancel_right, UnitaryCircuit.op_comp, ← Matrix.mulVec_mulVec,
    fanout_mulVec p pre (List.nodup_append.mp hn).1]
  change (weightedFourier p 1)ᴴ r (a + e) * (QuditPauli.phaseChar p (z * a) *
    ((seed p).op *ᵥ zeroProbe p φ)
      (before p pre.toFinset (pack p (fun i => y i -
        if i ∈ post.toFinset then a + e else 0) a))) = _
  rw [prefix_suffix p pre post hn ha, seed_zeroProbe, weightedFourier_adjoint_apply]
  simp only [Units.val_one, one_mul]
  change (amplitude p * QuditPauli.phaseChar p (-(r * (a + e)))) *
      (QuditPauli.phaseChar p (z * a) * (amplitude p * _)) = _
  have hchar : QuditPauli.phaseChar p (-(r * (a + e))) * QuditPauli.phaseChar p (z * a) =
      QuditPauli.phaseChar p (-(r * e)) * QuditPauli.phaseChar p (-((r - z) * a)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [← amplitude_sq]
  calc
    _ = (amplitude p * amplitude p) *
        (QuditPauli.phaseChar p (-(r * (a + e))) * QuditPauli.phaseChar p (z * a)) *
          φ (backShift p a (unshift p post.toFinset e y)) := by ring
    _ = _ := by rw [hchar]; ring

end FTQCLean.AharonovBenOr.Cat.Probe.Fault
