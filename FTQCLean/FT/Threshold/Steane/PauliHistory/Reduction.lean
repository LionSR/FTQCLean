/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.PauliHistory.Basis
import FTQCLean.FT.Threshold.Steane.PauliHistory.Transport
import FTQCLean.FT.Threshold.Steane.PauliHistory.Boundary

/-!
# One level of Steane reduction with classically correlated Pauli labels

The fine realizations execute the scheduled syndrome factories, ECs and gate
columns. They allow all seven H or CNOT columns and all verifier readout wires
in both attempts to be faulty in the same history. The remaining EC locations
execute ideally. The coarse realizations apply logical normalizer Paulis at
flagged vertices. The syndrome records are marginalized on the fine side.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Wiring

namespace Steane713.Syndrome.PauliHistory

variable {E Ref Out : Type*} [DecidableEq E] {n : ℕ} [Fintype Ref] [Fintype Out] [DecidableEq Out]
variable (s : Schedule E n) (l : Resident s) (decode : Registers → Out) (d : Input Ref)

noncomputable def logicalModel : NoisyCircuit (Fin n) Out where
  Real B := {N : Fin n → Bool → Normal // ∀ i ∉ B, ∀ b, N i b = 1}
  out r := logicalOut decode d (coarse s l r.val)
  ideal := logicalOut decode d (coarse s l 1)
  isProbDist_out _ := logical_prob ..
  isProbDist_ideal := logical_prob ..
  out_empty r := by
    have eq : r.val = 1 := funext fun i => funext fun b => r.property i (notMem_empty i) b
    rw [eq]

variable [Fintype E]

noncomputable def physicalModel : NoisyCircuit (Wiring.Site E n) Out where
  Real Φ := {h : Labels E n // h.Confined Φ}
  out r := physicalOut decode d (program s l r.val)
  ideal := logicalOut decode d (coarse s l 1)
  isProbDist_out r := by rw [output_eq]; exact logical_prob ..
  isProbDist_ideal := logical_prob ..
  out_empty r := by
    have empty (i : Fin n) : i ∉ bad s.wire (∅ : Finset (Wiring.Site E n)) := by
      intro hi
      simpa using (flag_rule s.wire _ i).mp hi
    have eq : r.val.normal = 1 := funext fun i => funext fun b =>
      good_normal s r.property (empty i) b
    rw [output_eq, program_logical, eq]

/-- A concrete coarse realization for every physical history, including paths
with any number of permitted faulty locations in a bad rectangle. -/
noncomputable def reduction :
    LevelReduction (physicalModel s l decode d) (logicalModel s l decode d) where
  bad := bad s.wire
  malignant i := (region (EC := Layout.ThreeRound.Address) (Gate := Wire)
    s.wire ∅ i).powersetCard 2
  sim := by
    intro Φ r
    refine ⟨⟨r.val.normal,fun _ hi => good_normal s r.property hi⟩, ?_⟩
    exact ((output_eq decode d _).trans (congrArg (logicalOut decode d)
      (program_logical s l r.val))).symm
  exists_disjoint_witness Φ := disjoint_witness s.wire Φ Subset.rfl (empty_subset _)

/-- The original hidden-variable mixture and its final decoded Z readout are
preserved exactly. Each reduced rate has the corresponding H or CNOT coefficient. -/
theorem reduce_history {I : Type*} [Fintype I]
    (ν : AdvNoise (physicalModel s l decode d) I) {q : ℝ} (rate : ∀ a, ν.rate a ≤ q) :
    let R := reduction s l decode d
    (R.reduce ν).w = ν.w ∧ (∀ i, (R.reduce ν).path i = bad s.wire (ν.path i)) ∧
      (R.reduce ν).out = ν.out ∧ ∀ i, (R.reduce ν).rate i ≤ (s.ports i).pairs * q ^ 2 := by
  let R := reduction s l decode d
  refine ⟨rfl, fun _ => rfl, R.reduce_out ν, fun i => ?_⟩
  calc (R.reduce ν).rate i ≤ R.enumerator i q := R.rate_le_enumerator ν.rate_nonneg rate i
    _ = _ := by
      rw [R.enumerator_eq_card_mul (t := 1) (fun _ h => (mem_powersetCard.mp h).2)]
      change (((region (EC := Layout.ThreeRound.Address) (Gate := Wire) s.wire ∅ i).powersetCard
        2).card : ℝ) * q ^ 2 = _
      rw [card_powersetCard, s.full_pairs]

/-- Uniform one-level simulation for finite classical Pauli histories. -/
theorem one_level (I : Type*) [Fintype I] (q : ℝ) :
    LevelReduces I (physicalModel s l decode d) (logicalModel s l decode d)
      q (138020805 * q ^ 2) := by
  intro ν rate
  let R := reduction s l decode d
  have h := reduce_history s l decode d ν rate
  refine ⟨R.reduce ν, h.2.2.1, fun i => (h.2.2.2 i).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
  cases s.ports i <;> norm_num [Ports.pairs]

end Steane713.Syndrome.PauliHistory
