/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.TailHistory

/-!
# Exact worst-case phase headroom of a coordinate set

Incoming nonzero coordinates outside the fault set remain fixed.
Inside the fault set every coordinate can be populated by one supported
phase word, even if several actual locations touched the same lane.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- Number of coordinates a phase word can occupy after an arbitrary
additive disturbance confined to `D`. Overlap with the incoming word
is counted once. -/
def phaseBudget (D : Finset I) (z : W) : ℕ := (wordSupport z \ D).card + D.card

theorem phaseBudget_le_sum (D : Finset I) (z : W) :
    phaseBudget D z ≤ hammingNorm z + D.card := by
  unfold phaseBudget
  rw [hammingNorm_eq_support_card]
  exact Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _

private theorem support_union_outside_card (D : Finset I) (z : W) :
    (D ∪ (wordSupport z \ D)).card = phaseBudget D z := by
  have hd : Disjoint D (wordSupport z \ D) :=
    Finset.disjoint_left.mpr fun i hi hz => (Finset.mem_sdiff.mp hz).2 hi
  rw [Finset.card_union_of_disjoint hd, phaseBudget, Nat.add_comm]

/-- Incoming support and all charged coordinates form one distinct set. -/
theorem phaseBudget_eq_card_union (D : Finset I) (z : W) :
    phaseBudget D z = (wordSupport z ∪ D).card := by
  rw [← Finset.sdiff_union_self_eq_union, Finset.union_comm, support_union_outside_card]

/-- A previous disturbance consumes headroom together with the current
extraction. Their shared coordinates require only one unit of radius. -/
theorem phaseBudget_add_le_union (D E : Finset I) (z t : W) (ht : wordSupport t ⊆ D) :
    phaseBudget E (t + z) ≤ phaseBudget (D ∪ E) z := by
  simp only [phaseBudget_eq_card_union]
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · rcases Finset.mem_union.mp (wordSupport_add t z hi) with hd | hz
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (ht hd))
    · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ hi)

/-- The exact worst-case phase budget bounds every actual label in the
Weyl expansion of a whole fault history. -/
theorem hammingNorm_add_le_phaseBudget (D : Finset I) (z t : W)
    (ht : wordSupport t ⊆ D) :
    hammingNorm (t + z) ≤ phaseBudget D z := by
  rw [hammingNorm_eq_support_card, ← support_union_outside_card]
  apply Finset.card_le_card
  intro i hi
  by_cases h : i ∈ D
  · exact Finset.mem_union_left _ h
  · have ht' : t i = 0 := by
      by_contra hne
      exact h (ht ((mem_wordSupport _ _).mpr hne))
    have hz : i ∈ wordSupport z := (mem_wordSupport _ _).mpr (fun hz =>
      ((mem_wordSupport _ _).mp hi) (by rw [Pi.add_apply, ht', hz, add_zero]))
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)

/-- Every lane may attain its worst-case contribution: fill the final
phase with one on `D` and leave the incoming word unchanged outside.
This is tight over the supported labels, independent of a particular
history's coefficients. -/
theorem phaseBudget_attained (D : Finset I) (z : W) :
    ∃ t : W, wordSupport t ⊆ D ∧ hammingNorm (t + z) = phaseBudget D z := by
  let t : W := fun i => if i ∈ D then 1 - z i else 0
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    by_contra hn
    exact ((mem_wordSupport _ _).mp hi) (ite_eq_right hn)
  · rw [hammingNorm_eq_support_card, ← support_union_outside_card]
    congr 1
    ext i
    by_cases hi : i ∈ D
    · simp [t, hi, sub_add_cancel]
    · simp [t, hi]

/-- Output with only shifts of the indicated data coordinates. This
stronger span distinguishes the effect of the ideal phase correction
from the incoming phase headroom it uses. -/
noncomputable def shiftSetSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ (R × Output I p → ℂ) :=
  Submodule.span ℂ {w | ∃ a : W, wordSupport a ⊆ D ∧
    ∃ η : OtherPorts I p → ℂ, w = dataSpectator (dataWeyl a 0 ψ) η}

theorem shiftSetSpan_le_weylSetSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    shiftSetSpan D ψ ≤ weylSetSpan D ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, η, rfl⟩
  exact dataSpectator_weyl_mem D ψ a 0 ha (by simp [wordSupport]) η

/-- An ideal phase correction applied after a faulty dit stage removes
both the surviving input phase and all phase labels the fault set
could have contributed. It leaves only shifts on that set. -/
theorem idealPhase_weylSetSpan {R : Type} (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (q : ℕ) (z raw : W) (D : Finset I) (ψ : R × W → ℂ)
    (hz : phaseBudget D z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ)) :
    liftDataBranch (idealPhaseBranch c C raw) w ∈ shiftSetSpan D ψ := by
  change w ∈ (shiftSetSpan D ψ).comap (liftDataBranch (idealPhaseBranch c C raw))
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, t, ha, ht, η, rfl⟩
  have hh := (hammingNorm_add_le_phaseBudget D z t ht).trans hz
  have hn : 2 * hammingNorm (t + z) + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm (t + z) + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast hn
  change liftDataBranch (idealPhaseBranch c C raw)
    (dataSpectator (dataWeyl a t (dataWeyl 0 z ψ)) η) ∈ shiftSetSpan D ψ
  rw [liftDataBranch_dataSpectator, dataWeyl_phase_dataWeyl,
    idealPhaseBranch_dataWeyl c C raw a _ ψ hψ (hcast.trans hd), dataSpectator_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, η, rfl⟩)

/-- A concrete stitched recovery with simultaneous replacements in its
dit tail. The first extraction sees only the original dit word, while
the ideal phase half uses the exact worst-case phase budget. Both raw
results and the full earlier spectator ket remain coherent. -/
theorem TailHistory.beforeIdealPhase {R : Type} {B : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List (PrivateReports.Site I p)}
    (H : TailHistory B q s.order waits) (c : I → (ZMod p)ˣ)
    (C : LinearCode (ZMod p) I) (qZ : ℕ) (e z b : W) (he : hammingNorm e ≤ q)
    (hd : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget H.coordinates z ≤ qZ)
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (raw : Raw I p) (rawZ : W) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    liftDataBranch (idealPhaseBranch c C rawZ)
      (selectRaw raw (runTail B s.visits e b ψ' (evalHistory H.steps))) ∈
      shiftSetSpan H.coordinates ψ := by
  intro ψ'
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := H.recovered e b he hd ψ' raw
  rw [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h
  exact idealPhase_weylSetSpan c C qZ z rawZ H.coordinates ψ hz hD hF _ h

end FTQCLean.AharonovBenOr.RecoveryFaultSets
