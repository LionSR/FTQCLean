/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.StitchedTailHistories

/-! # Physical histories of copy-SUM replacements -/

open Matrix
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport FeedbackGate RepeatedExtraction RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "CopyGate" => Gate (fun _ : Wire => ZMod p)

noncomputable local instance codeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- All data and report wires over a set of data coordinates. -/
def columns (D : Finset I) : Finset (RepeatedExtraction.Site I I) :=
  Finset.univ.filter fun s => s.2 ∈ D

@[simp] theorem mem_columns (D : Finset I) (s : RepeatedExtraction.Site I I) :
    s ∈ columns D ↔ s.2 ∈ D := by simp [columns]

/-- An addressed history on the actual complete extraction schedule. -/
structure ExtractionHistory (s : Schedule I) (p : ℕ) [Fact p.Prime] where
  steps : List (Step (fun _ : RepeatedExtraction.Site I I => ZMod p))
  schedule_eq : steps.map Step.gate = addressedExtraction s.visits

/-- Count each distinct data coordinate of an original fault once,
including when several of its couplings were replaced. -/
def ExtractionHistory.coordinates {s : Schedule I} (H : ExtractionHistory s p) : Finset I :=
  (faultPorts H.steps).image Prod.snd

theorem extraction_columns_closed (D : Finset I) (visits : List (I × I)) (g : CopyGate)
    (hg : g ∈ addressedExtraction visits) :
    Disjoint (columns D) g.ports ∨ g.ports ⊆ columns D := by
  obtain ⟨v, _, rfl⟩ : ∃ v ∈ visits, addressed (extractionGate v) = g := by
    rw [addressedExtraction, extractionSchedule, List.map_map] at hg
    exact List.mem_map.mp hg
  have hcoord (w : Wire) (hw : w ∈ (addressed (extractionGate (p := p) v)).ports) :
      w.2 = v.2 := by
    change w ∈ {(none, v.2), (some v.1, v.2)} at hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.snd (Finset.mem_singleton.mp h)
  by_cases h : v.2 ∈ D
  · exact Or.inr fun w hw => (mem_columns _ _).mpr (hcoord _ hw ▸ h)
  · exact Or.inl (Finset.disjoint_left.mpr fun w hw hw' =>
      h (hcoord _ hw' ▸ (mem_columns _ _).mp hw))

/-- One exact output factor for all copy-SUM replacements. The ideal
suffix can spread a fault across the report banks in its own column. -/
theorem ExtractionHistory.factor {s : Schedule I} (H : ExtractionHistory s p) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Wire => ZMod p) (columns H.coordinates),
      evalHistory H.steps = E * eval (addressedExtraction s.visits) := by
  obtain ⟨E, hE, hEq⟩ := evalHistory_factor H.steps
  have hf : faultPorts H.steps ⊆ columns H.coordinates :=
    fun w hw => (mem_columns _ _).mpr (Finset.mem_image_of_mem _ hw)
  have hc (g : CopyGate) (hg : g ∈ H.steps.map Step.gate) :
      Disjoint (columns H.coordinates) g.ports ∨ g.ports ⊆ columns H.coordinates :=
    extraction_columns_closed _ _ _ (H.schedule_eq ▸ hg)
  exact ⟨E, ManyBody.supportedOperators_mono (historyForward_subset_of_closed _ hf hc) hE,
    by rwa [H.schedule_eq] at hEq⟩

/-- Attach the resident reserve and clean workspace after extraction.
The input to this map already contains each actual raw wire. -/
def attachTail (b : W) (v : Input I p) : Output I p :=
  PrivateReports.prepared (((wordBasis v).1, b), (wordBasis v).2)

/-- Physical evaluation across the extraction-to-tail boundary. `A` is
the extraction operator and `T` the compiled tail operator. Supplied
uniform targets and the basis reserve are retained in the amplitudes. -/
noncomputable def runHalf {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (A : Matrix (Input I p) (Input I p) ℂ)
    (T : Matrix (Output I p) (Output I p) ℂ) : R × Output I p → ℂ :=
  fun y => ∑ c : C, ∑ t : I → C,
    (T.submatrix id (attachTail b) * A) y.2 (inputBasis e c t) *
      (targetAmplitude C * ψ (y.1, c))

/-- Linearity in the entire extraction operator. -/
noncomputable def runHalfLinear {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (T : Matrix (Output I p) (Output I p) ℂ) :
    Matrix (Input I p) (Input I p) ℂ →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun A := runHalf C e b ψ A T
  map_add' A B := by
    funext y
    simp only [runHalf, Matrix.mul_add, Matrix.add_apply, add_mul, Pi.add_apply,
      Finset.sum_add_distrib]
  map_smul' t A := by
    funext y
    simp only [runHalf, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]

@[simp] theorem runHalfLinear_apply {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (T : Matrix (Output I p) (Output I p) ℂ)
    (A : Matrix (Input I p) (Input I p) ℂ) :
    runHalfLinear C e b ψ T A = runHalf C e b ψ A T := rfl

/-- Moving a tail factor to its output keeps the same input and
spectator amplitudes. -/
theorem runHalf_tail_mul {R : Type} (C : LinearCode (ZMod p) I) (e b : W)
    (ψ : R × C → ℂ) (A : Matrix (Input I p) (Input I p) ℂ)
    (E T : Matrix (Output I p) (Output I p) ℂ) :
    runHalf C e b ψ A (E * T) = outputAction E (runHalf C e b ψ A T) := by
  classical
  have hsub : (E * T).submatrix id (attachTail b) = E * T.submatrix id (attachTail b) := rfl
  funext ⟨r, y⟩
  let U := T.submatrix id (attachTail b) * A
  let k (c : C) := targetAmplitude C * ψ (r, c)
  change (∑ c : C, ∑ t : I → C,
      ((E * T).submatrix id (attachTail b) * A) y (inputBasis e c t) * k c) =
    ∑ x, E y x * ∑ c : C, ∑ t : I → C, U x (inputBasis e c t) * k c
  rw [hsub, Matrix.mul_assoc]
  change (∑ c : C, ∑ t : I → C, (E * U) y (inputBasis e c t) * k c) =
    ∑ x, E y x * ∑ c : C, ∑ t : I → C, U x (inputBasis e c t) * k c
  have hm (v : Input I p) : (E * U) y v = ∑ x, E y x * U x v := by rw [Matrix.mul_apply]
  simp only [hm, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have h (c : C) :
      (∑ t : I → C, ∑ x : Output I p,
        E y x * (U x (inputBasis e c t) * k c)) =
      ∑ x : Output I p, ∑ t : I → C, E y x * (U x (inputBasis e c t) * k c) := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

end FTQCLean.AharonovBenOr.RecoveryFaultSets
