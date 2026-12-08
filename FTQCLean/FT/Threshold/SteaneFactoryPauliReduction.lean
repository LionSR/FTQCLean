/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryColumnCover

/-! # One-level Steane simulation with faults on every EC location

Realizations are arbitrary fixed classical Pauli histories contained in the
declared physical fault set. The normalized EC is branchwise equal to the
native twelve-factory circuit, including both-rejected records. Each good
rectangle gets at most one data/report column from its one physical address.
Flagged rectangles retain the unrestricted signed normalizer and the same
causal ownership as the resident H/CNOT schedule.
-/

open Matrix Finset ExRecWiring Steane713.Syndrome Steane713.Syndrome.Wiring
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.WaitHistory

namespace Steane713.Ancilla.FactoryHistory

variable {E Ref Out : Type*} [Fintype E] [DecidableEq E] {n : ℕ} [Fintype Ref] [DecidableEq Out]
variable (s : Schedule E n) (l : Resident s) (decode : Registers → Out) (d : Input Ref)

theorem all_output {h : LayoutHistory E n} {Φ : Finset (Wiring.Site E n)} (inside : h.path ⊆ Φ) :
    distribution (assembly s l h.compile) decode d =
      logicalOut decode d (coarse s l (normals s l Φ h.normalized)) := by
  refine (distribution_congr s l (a := h.compile) (b := h.normalized)
    rfl (fun e r => ?_) decode d).trans (output_eq_cover s l decode d (original_cover s h Φ inside))
  apply LinearMap.ext
  intro x
  exact (ec_eq (h.ec e) r x).symm.trans (normalized_ec (h.ec e) r x)

variable [Fintype Out]

noncomputable def allModel : NoisyCircuit (Wiring.Site E n) Out where
  Real Φ := {h : LayoutHistory E n // h.path ⊆ Φ}
  out r := distribution (assembly s l r.val.compile) decode d
  ideal := logicalOut decode d (coarse s l 1)
  isProbDist_out r := by rw [all_output s l decode d r.property]; exact logical_prob ..
  isProbDist_ideal := logical_prob ..
  out_empty r := by
    have good (i : Fin n) : i ∉ bad s.wire (∅ : Finset (Wiring.Site E n)) := by
      intro hi
      simpa using (flag_rule s.wire _ i).mp hi
    have clean : normals s l ∅ r.val.normalized = 1 :=
      funext fun i => funext (good_normal s l r.val.normalized (good i))
    rw [all_output s l decode d r.property,clean]

noncomputable def allReduction :
    LevelReduction (allModel s l decode d) (logicalModel s l decode d) where
  bad := bad s.wire
  malignant := (WaitHistory.reduction s l decode d).malignant
  sim := by
    intro Φ r
    exact ⟨⟨normals s l Φ r.val.normalized, fun _ hi => good_normal s l _ hi⟩,
      (all_output s l decode d r.property).symm⟩
  exists_disjoint_witness := (WaitHistory.reduction s l decode d).exists_disjoint_witness

theorem all_history {I : Type*} [Fintype I] (ν : AdvNoise (allModel s l decode d) I)
    {q : ℝ} (rates : ∀ a, ν.rate a ≤ q) :
    let R := allReduction s l decode d
    (R.reduce ν).w = ν.w ∧ (∀ i, (R.reduce ν).path i = bad s.wire (ν.path i)) ∧
      (R.reduce ν).out = ν.out ∧ ∀ i, (R.reduce ν).rate i ≤ (s.ports i).pairs * q ^ 2 := by
  let R := allReduction s l decode d
  refine ⟨rfl, fun _ => rfl, R.reduce_out ν, fun i => ?_⟩
  calc (R.reduce ν).rate i ≤ R.enumerator i q := R.rate_le_enumerator ν.rate_nonneg rates i
    _ = _ := pair_enumerator s l decode d i q

theorem all_one_level (I : Type*) [Fintype I] (q : ℝ) :
    LevelReduces I (allModel s l decode d) (logicalModel s l decode d) q (138020805 * q ^ 2) := by
  intro ν rates
  have eq := all_history s l decode d ν rates
  refine ⟨(allReduction s l decode d).reduce ν,eq.2.2.1,fun i => (eq.2.2.2 i).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
  cases s.ports i <;> norm_num [Ports.pairs]

end Steane713.Ancilla.FactoryHistory
