/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeFaultSchedule
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ProbeVerification

/-!
# Physical faulty phase branches

The fault schedule keeps the same fresh probe and terminal basis readout
as the ideal phase verifier. A fixed faulty branch shifts the report and
translates the candidate on the suffix. Its Kraus map includes the identity
on arbitrary reference registers and does not normalize the report weight.
-/

open Matrix ManyBody QuantumCircuit
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.Cat.Probe.Fault

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

noncomputable abbrev openProbe (pre post : List I) (e z : ZMod p) :
    Circuit (geometry I) KrausGate (Ports I p) (System I p) :=
  (Circuit.ofLayer (freshLayer p)).comp (faultCore p pre post e z).toCircuit

noncomputable abbrev schedule (pre post : List I) (e z : ZMod p) :
    Circuit (geometry I) KrausGate (Ports I p) (Ports I p) :=
  (openProbe p pre post e z).comp (Circuit.ofLayer (readLayer p))

noncomputable def outcome (pre post : List I) (e z : ZMod p)
    (q : (schedule p pre post e z).Index) : ZMod p :=
  readValue p
    (((openProbe p pre post e z).compIndexEquiv (Circuit.ofLayer (readLayer p)) q).2.1)

/-- Actual output branch for the chosen probe report. -/
noncomputable def selected (pre post : List I) (e z r : ZMod p) :
    (schedule p pre post e z).Index := by
  let b : (freshLayer (I := I) p).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by cases s <;> exact ()⟩
  let o : (readLayer (I := I) p).Index :=
    ⟨fun c => (Finset.notMem_empty _ c.property).elim, fun ⟨s, _⟩ => by
      cases s with
      | none => exact r
      | some _ => exact ()⟩
  let first := ((Circuit.ofLayer (freshLayer p)).compIndexEquiv
    (faultCore p pre post e z).toCircuit).symm ⟨⟨b, ()⟩, default⟩
  exact ((openProbe p pre post e z).compIndexEquiv (Circuit.ofLayer (readLayer p))).symm
    ⟨first, ⟨o, ()⟩⟩

private theorem core_kraus (pre post : List I) (e z : ZMod p)
    (q : (faultCore p pre post e z).toCircuit.Index) :
    (faultCore p pre post e z).toCircuit.kraus KrausGate.ev q =
      (faultCore p pre post e z).op := by
  have hfan (xs : List I) : (fanout p xs).phase = 1 := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [fanout, UnitaryCircuit.comp, copy, UnitaryCircuit.gate,
        UnitaryCircuit.ofLayer, ih]
  have h : (faultCore p pre post e z).phase = 1 := by
    simp [faultCore, UnitaryCircuit.comp, UnitaryCircuit.adjoint, faultGate, seed,
      UnitaryCircuit.onsite, UnitaryCircuit.ofLayer, hfan]
  rw [UnitaryCircuit.kraus_eq_smul_op, h, star_one, one_smul]

private theorem openProbe_kraus (pre post : List I) (e z : ZMod p)
    (q : (openProbe p pre post e z).Index) (y : Word I p) (x : Data I p) :
    (openProbe p pre post e z).kraus KrausGate.ev q y (port p x) =
      (faultCore p pre post e z).op y (pack p x 0) := by
  rw [Circuit.kraus_comp, core_kraus, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, freshLayer_kraus, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def physicalBranch (pre post : List I) (e z : ZMod p)
    (q : (schedule p pre post e z).Index) : Matrix (Data I p) (Data I p) ℂ :=
  fun y x => (schedule p pre post e z).kraus KrausGate.ev q (port p y) (port p x)

private theorem physicalBranch_on_record (pre post : List I) (e z : ZMod p)
    (q : (schedule p pre post e z).Index) (y x : Data I p) :
    physicalBranch p pre post e z q y x =
      (faultCore p pre post e z).op (pack p y (outcome p pre post e z q)) (pack p x 0) := by
  unfold physicalBranch
  rw [Circuit.kraus_comp, Matrix.mul_apply]
  simp only [Circuit.kraus_ofLayer, readLayer_kraus, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, openProbe_kraus, outcome]

/-- The model of the actual faulty candidate branch. The ideal probe
branch appears at the shifted report, with the indicated row permutation. -/
noncomputable def branch (S : Finset I) (e z r : ZMod p) : Matrix (Data I p) (Data I p) ℂ :=
  fun y x => QuditPauli.phaseChar p (-(r * e)) *
    Probe.branch p (r - z) (unshift p S e y) x

theorem branch_mulVec (S : Finset I) (e z r : ZMod p) (φ : Data I p → ℂ) (y : Data I p) :
    (branch p S e z r *ᵥ φ) y =
      QuditPauli.phaseChar p (-(r * e)) * (Probe.branch p (r - z) *ᵥ φ) (unshift p S e y) := by
  rw [Matrix.mulVec, dotProduct]
  change (∑ x, (QuditPauli.phaseChar p (-(r * e)) *
    Probe.branch p (r - z) (unshift p S e y) x) * φ x) =
      QuditPauli.phaseChar p (-(r * e)) * ∑ x, Probe.branch p (r - z) (unshift p S e y) x * φ x
  simp only [mul_assoc, ← Finset.mul_sum]

omit [DecidableEq I] in
private theorem zeroProbe_single (x : Data I p) :
    zeroProbe p (Pi.single x 1) = Pi.single (pack p x 0) 1 := by
  funext z
  obtain ⟨⟨w,a⟩, rfl⟩ := (split p).surjective z
  have hp : pack p w a = pack p x 0 ↔ w = x ∧ a = 0 := by
    change (split p) (w,a) = (split p) (x,0) ↔ _
    rw [(split p).injective.eq_iff, Prod.mk.injEq]
  change (if a = 0 then (Pi.single x (1 : ℂ) : Data I p → ℂ) w else 0) =
    (Pi.single (pack p x 0) (1 : ℂ) : Word I p → ℂ) (pack p w a)
  simp only [Pi.single_apply, hp]
  by_cases hw : w = x <;> by_cases ha : a = 0 <;> simp [hw, ha]

/-- Every branch of the physical circuit, without selecting or
normalizing the report. -/
theorem physicalBranch_eq (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z : ZMod p) (q : (schedule p pre post e z).Index) :
    physicalBranch p pre post e z q = branch p post.toFinset e z (outcome p pre post e z q) := by
  ext y x
  rw [physicalBranch_on_record]
  have h := faultCore_mulVec p pre post hn ha e z (Pi.single x 1) y (outcome p pre post e z q)
  rw [core_mulVec p (pre ++ post) hn ha, zeroProbe_single p, mulVec_single_one] at h
  change (faultCore p pre post e z).op (pack p y (outcome p pre post e z q)) (pack p x 0) = _ at h
  rw [h]
  simp only [branch, Probe.branch, Pi.single_apply, mul_ite, mul_one, mul_zero]

theorem selectedBranch_eq (pre post : List I) (hn : (pre ++ post).Nodup)
    (ha : ∀ i, i ∈ pre ++ post) (e z r : ZMod p) :
    physicalBranch p pre post e z (selected p pre post e z r) = branch p post.toFinset e z r := by
  have hr : outcome p pre post e z (selected p pre post e z r) = r := by
    simp only [outcome, selected, Equiv.apply_symm_apply]
    rfl
  rw [physicalBranch_eq p pre post hn ha, hr]

end FTQCLean.AharonovBenOr.Cat.Probe.Fault
