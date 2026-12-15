/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Circuit
import FTQCLean.Stabilizer.LocalStochasticSet

/-!
# One noise law on a circuit and its ancilla towers

Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem `thm:main`, lines 139–154) assumes one
adversarial local stochastic noise model of rate `p` on the whole simulating circuit. This file
builds the probability space of such a law on the locations `α` of a circuit together with the
locations of `N` circuits `Y k` that prepare its ancillas (`JointLoc`). A sample is

* a fault path `Ψ`, a set of locations, of law `w`, local stochastic of rate `p` on all
  locations;
* the adversary's choice, of conditional law `κ Ψ` given the fault path: a value at the
  locations of the circuit, and a Pauli operator on the qubits of every tower location
  (`TowerChoice`); only the choices at faulty locations act;
* the ideal record of every tower, independent of the rest, of law the product of the ideal
  record laws (`recWeight`). The noisy record of a tower with faults `F` is the ideal record
  plus the flip of `F` (`FTQCLean.Tower.Circ.out_eq`), so sampling the ideal record
  independently of the faults gives the outcome law of the noisy tower.

The weight of a sample is `jointWeight w κ`, or `jointWeightRec w κ` for a kernel `κ` that also
sees the ideal records of the towers. The fault path of a tower is the restriction of the
global fault path to its locations (`towerPath`), local stochastic of rate `p`, and its faults
are the adversary's Pauli choices there, admissible by construction (`adm_towerFault`). The
single-shot line instantiates this law in `FT/SingleShotJointNoise.lean`.

## Main definitions

* `ConstantOverheadJointNoise.JointLoc`, `ConstantOverheadJointNoise.JointSampleOf`: the
  locations and the sample space.
* `ConstantOverheadJointNoise.towerPath`, `ConstantOverheadJointNoise.towerFault`: the fault
  path and the faults of a tower.
* `ConstantOverheadJointNoise.recWeight`, `ConstantOverheadJointNoise.jointWeight`: the law of
  the ideal records and the weight of a sample.
* `ConstantOverheadJointNoise.jointWeightRec`: the weight of a sample for a kernel that sees the
  ideal records.

## Main statements

* `ConstantOverheadJointNoise.isLocalStochasticSet_towerPath`,
  `ConstantOverheadJointNoise.adm_towerFault`: the fault path of a tower is local stochastic and
  its faults are admissible.
* `ConstantOverheadJointNoise.sum_jointWeight`, `ConstantOverheadJointNoise.sum_jointWeightRec`:
  the joint weights are probability laws.
* `ConstantOverheadJointNoise.sum_jointWeightRec_filter`: the fault path has law `w` under the
  joint weight, whatever the kernel.
* `ConstantOverheadJointNoise.IsLocalStochasticSet.jointWeightRec`: a random set of the fault path
  keeps its local stochastic law under the joint weight.
-/

open Finset Matrix

namespace ConstantOverheadJointNoise

open SmallSetFlip FTQCLean.Tower

/-! ## The sample space of the joint noise -/

section Joint

variable {N : ℕ} {Out : Type} (Y : Fin N → Circ Out) (α : Type*)

/-- **The locations of the protocol**: the locations `α` of the circuit and the locations of the
`N` circuits `Y k` (the towers preparing the ancillas). -/
abbrev JointLoc : Type _ := α ⊕ (Σ k : Fin N, (Y k).Loc)

/-- The adversary's choice at the tower locations: a Pauli operator, as a symplectic vector, on
the qubits of every location; it acts only where the location is faulty. -/
def TowerChoice : Type :=
  (k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}

/-- The ideal records of the towers, one per location of every tower. -/
def TowerRec : Type := (k : Fin N) → (Y k).Loc → F2

/-- **The sample space of the joint noise, for any choices at the circuit locations**: a fault
path on all locations, the adversary's choice at the circuit locations (a value of `C`, such as
the error vectors of a single-shot extraction circuit, `FTQCLean/FT/SingleShotJointNoise.lean`)
and a Pauli operator at every tower location, and the ideal records of the towers. -/
def JointSampleOf (C : Type*) : Type _ :=
  (Finset (JointLoc Y α) × (C × TowerChoice Y)) × TowerRec Y

instance instFintypeTowerChoice : Fintype (TowerChoice Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (l : (Y k).Loc) →
    {v : Symp (Y k).Q F2 // Symp.support v ⊆ ((Y k).frag.op l).support}))

instance instFintypeTowerRec : Fintype (TowerRec Y) :=
  inferInstanceAs (Fintype ((k : Fin N) → (Y k).Loc → F2))

instance instFintypeJointSampleOf [Fintype α] [DecidableEq α] (C : Type*) [Fintype C] :
    Fintype (JointSampleOf Y α C) :=
  inferInstanceAs (Fintype ((Finset (JointLoc Y α) × (C × TowerChoice Y)) × TowerRec Y))

variable {Y α}

/-- The fault path of the tower `k`: the locations of `Y k` in the fault path `Ψ`. -/
noncomputable def towerPath (Ψ : Finset (JointLoc Y α)) (k : Fin N) : Finset (Y k).Loc :=
  Ψ.preimage (fun l => Sum.inr ⟨k, l⟩)
    (Function.Injective.injOn (f := fun l : (Y k).Loc => (Sum.inr ⟨k, l⟩ : JointLoc Y α))
      fun _ _ h => by simpa using h)

@[simp] theorem mem_towerPath {Ψ : Finset (JointLoc Y α)} {k : Fin N} {l : (Y k).Loc} :
    l ∈ towerPath Ψ k ↔ Sum.inr ⟨k, l⟩ ∈ Ψ := by
  exact Finset.mem_preimage

/-- The faults of the tower `k`: the adversary's Pauli operator at the faulty locations of the
tower, the identity elsewhere. -/
noncomputable def towerFault (Ψ : Finset (JointLoc Y α)) (c : TowerChoice Y) (k : Fin N) :
    (Y k).Loc → Symp (Y k).Q F2 :=
  fun l => if l ∈ towerPath Ψ k then (c k l).val else 0

/-- The faults of a tower are admissible on its fault path. -/
theorem adm_towerFault (Ψ : Finset (JointLoc Y α)) (c : TowerChoice Y) (k : Fin N) :
    (Y k).frag.Adm (towerPath Ψ k) (towerFault Ψ c k) := by
  refine ⟨fun l hl => by simp [towerFault, hl], fun l => ?_⟩
  unfold towerFault
  split_ifs
  · exact (c k l).property
  · simp [Symp.support]

/-- The fault path of a tower is local stochastic with the rate of the fault path on all
locations. -/
theorem isLocalStochasticSet_towerPath [Fintype α] [DecidableEq α]
    {w : Finset (JointLoc Y α) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) (k : Fin N) :
    IsLocalStochasticSet w (fun Ψ => towerPath Ψ k) p :=
  isLocalStochasticSet_of_embedding hw _
    ⟨fun l => Sum.inr ⟨k, l⟩, Sum.inr_injective.comp sigma_mk_injective⟩
    fun _ _ hl => mem_towerPath.1 hl

/-- **The law of the ideal records of the towers**: the product of the ideal record laws. -/
noncomputable def recWeight (s : TowerRec Y) : ℝ := ∏ k, (Y k).frag.recLaw (s k)

theorem recWeight_nonneg (s : TowerRec Y) : 0 ≤ recWeight s :=
  prod_nonneg fun _ _ => Frag.recLaw_nonneg _ _

theorem sum_recWeight : ∑ s : TowerRec Y, recWeight s = 1 := by
  have h := Fintype.prod_sum fun k (j : (Y k).Loc → F2) => (Y k).frag.recLaw j
  rw [prod_eq_one fun k _ => Frag.sum_recLaw _] at h
  exact h.symm

variable [Fintype α]

/-- **The weight of a sample of the joint noise**: the law `w` of the fault path, the kernel `κ`
of the adversary's choices given the fault path, and the independent law of the ideal records
of the towers. -/
noncomputable def jointWeight {X : Type*} (w : Finset (JointLoc Y α) → ℝ)
    (κ : Finset (JointLoc Y α) → X → ℝ) (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) : ℝ :=
  w ω.1.1 * κ ω.1.1 ω.1.2 * recWeight ω.2

variable {X : Type*} [Fintype X] {w : Finset (JointLoc Y α) → ℝ}
  {κ : Finset (JointLoc Y α) → X → ℝ}

omit [Fintype X] in
theorem jointWeight_nonneg [DecidableEq α] {π : JointLoc Y α → ℝ} (hw : IsLocalStochastic w π)
    (hκ0 : ∀ Ψ x, 0 ≤ κ Ψ x) (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) :
    0 ≤ jointWeight w κ ω :=
  mul_nonneg (mul_nonneg (hw.nonneg _) (hκ0 _ _)) (recWeight_nonneg _)

theorem sum_jointWeight [DecidableEq α] {π : JointLoc Y α → ℝ} (hw : IsLocalStochastic w π)
    (hκ1 : ∀ Ψ, ∑ x, κ Ψ x = 1) :
    ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y, jointWeight w κ ω = 1 := by
  unfold jointWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, sum_recWeight, mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, hκ1, mul_one]
  exact hw.sum_eq_one

omit [Fintype X] in
/-- **The weight of a sample of the joint noise for a kernel that sees the ideal records**: the
law `w` of the fault path, the kernel `κ` of the adversary's choices given the fault path and the
ideal records of the towers, and the independent law of the ideal records. A kernel that does not
look at the records gives `jointWeight`. -/
noncomputable def jointWeightRec (w : Finset (JointLoc Y α) → ℝ)
    (κ : Finset (JointLoc Y α) → TowerRec Y → X → ℝ)
    (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) : ℝ :=
  w ω.1.1 * κ ω.1.1 ω.2 ω.1.2 * recWeight ω.2

variable {κR : Finset (JointLoc Y α) → TowerRec Y → X → ℝ}

omit [Fintype X] in
theorem jointWeightRec_nonneg [DecidableEq α] {π : JointLoc Y α → ℝ}
    (hw : IsLocalStochastic w π) (hκ0 : ∀ Ψ r x, 0 ≤ κR Ψ r x)
    (ω : (Finset (JointLoc Y α) × X) × TowerRec Y) : 0 ≤ jointWeightRec w κR ω :=
  mul_nonneg (mul_nonneg (hw.nonneg _) (hκ0 _ _ _)) (recWeight_nonneg _)

/-- **The fault path has law `w` under the joint weight**, for every kernel normalized at every
fault path and every record: the samples whose fault path has a property `P` weigh the
`w`-probability of `P`. -/
theorem sum_jointWeightRec_filter (P : Finset (JointLoc Y α) → Prop)
    [DecidablePred P] (hκ1 : ∀ Ψ r, ∑ x, κR Ψ r x = 1) :
    ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y with P ω.1.1, jointWeightRec w κR ω =
      ∑ Ψ with P Ψ, w Ψ := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => ?_
  by_cases hP : P Ψ
  · simp only [hP, ↓reduceIte, jointWeightRec]
    rw [Finset.sum_comm]
    calc ∑ r, ∑ x, w Ψ * κR Ψ r x * recWeight r = ∑ r, w Ψ * recWeight r * ∑ x, κR Ψ r x :=
          sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = w Ψ := by simp_rw [hκ1, mul_one, ← mul_sum, sum_recWeight, mul_one]
  · simp only [hP, ↓reduceIte, sum_const_zero]

theorem sum_jointWeightRec [DecidableEq α] {π : JointLoc Y α → ℝ} (hw : IsLocalStochastic w π)
    (hκ1 : ∀ Ψ r, ∑ x, κR Ψ r x = 1) :
    ∑ ω : (Finset (JointLoc Y α) × X) × TowerRec Y, jointWeightRec w κR ω = 1 := by
  have h := sum_jointWeightRec_filter (w := w) (fun _ => True) hκ1
  rw [filter_true, filter_true] at h
  rw [h]
  exact hw.sum_eq_one

/-- A random set of the fault path that is local stochastic under `w` is local stochastic
under the joint weight, for every kernel normalized at every fault path and every record. -/
theorem IsLocalStochasticSet.jointWeightRec {γ : Type*} [DecidableEq γ]
    {Z : Finset (JointLoc Y α) → Finset γ} {p : ℝ} (hκ1 : ∀ Ψ r, ∑ x, κR Ψ r x = 1)
    (hZ : IsLocalStochasticSet w Z p) :
    IsLocalStochasticSet (jointWeightRec w κR) (fun ω => Z ω.1.1) p := fun A =>
  (sum_jointWeightRec_filter (fun Ψ => A ⊆ Z Ψ) hκ1).trans_le (hZ A)

end Joint

end ConstantOverheadJointNoise
